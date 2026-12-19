"""Exact global check for nine labels. No optimal deletion is assumed.

Reuse only the partition generators from four.py. Count UUU by testing
triples of points directly. Count both choices on each P pair or triple.
"""
from collections import Counter
from itertools import combinations
from math import factorial, prod

from four import columns, shapes, require


def profile(seq):
    return tuple(sorted(Counter(seq).values(), reverse=True))


def multiplicity(shape):
    return factorial(sum(shape)) // (prod(map(factorial, shape)) *
                                      prod(map(factorial, Counter(shape).values())))


def run():
    hist = Counter()
    checked = 0
    full, split = (3, 3, 3), (3, 3, 2, 1)
    for shape in shapes(9, 3):
        row = tuple(i for i, size in enumerate(shape) for _ in range(size))
        mult = multiplicity(shape) * 2**sum(size >= 2 for size in shape)
        triples = [(i,j,k) for i,j,k in combinations(range(9),3)
                   if len({row[i],row[j],row[k]}) == 3]
        for col in columns(row):
            ds = profile(col)
            if ds[0] > 3:
                continue
            checked += 1
            hits = [(i,j,k) for i,j,k in triples if col[i] != col[j] != col[k] != col[i]]
            u = len(hits)
            hist[u] += mult
            require((u == 6) == (shape == ds == full), (shape, ds, u))
            require(u == 6 or u >= 10, (shape, ds, u))
            require((u == 10) == ({shape, ds} == {full, split}), (shape, ds, u))
            if u <= 10:
                deletions = [v for v in range(9) if sum(v not in t for t in hits) == 4]
                expect = list(range(9)) if u == 6 else [
                    v for v in range(9) if row.count(row[v]) == 1 or col.count(col[v]) == 1]
                require(len(expect) == (9 if u == 6 else 1) and deletions == expect,
                        (row, col, u, deletions))
    require(hist[6] == 80640 and hist[10] == 2*9*hist[6], hist)
    print("Nine-point partition pairs after fixing row sizes:", checked)
    print("Strict labelled counts by UUU total:", dict(sorted(hist.items())))
    print("PASS. Every ten has exactly one optimal deletion, at the singleton.")


if __name__ == "__main__":
    run()
