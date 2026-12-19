"""Direct audit of the exceptional runner-up at ten.

Fix a row representative for each partition shape. Every partition of the
points into compatible columns is generated in order of first appearance.
No identity for matching counts or deficits is used to obtain the scores.
"""
from collections import Counter
from itertools import combinations
from math import factorial, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "missing-ninth"))
from four import columns, require, shapes


def run():
    seen = 0
    hist = Counter()
    types = {20: set(), 22: set()}
    for r in shapes(10, 3):
        row = tuple(i for i, t in enumerate(r) for _ in range(t))
        labelled = factorial(10) // (prod(map(factorial, r)) *
                                     prod(map(factorial, Counter(r).values())))
        orientations = 2**sum(t >= 2 for t in r)
        free = [(i,j,k) for i,j,k in combinations(range(10),3)
                if row[i] != row[j] != row[k] != row[i]]
        for col in columns(row):
            c = tuple(sorted(Counter(col).values(), reverse=True))
            if c[0] > 3:
                continue
            seen += 1
            u = sum(col[i] != col[j] != col[k] != col[i] for i,j,k in free)
            hist[u] += labelled * orientations
            if u in types:
                h = sum((3-r[row[i]])*(3-col.count(col[i])) for i in range(10))
                types[u].add((r,c,h))
    full = (3,3,3,1)
    split = (3,3,2,2)
    require(sorted(hist)[:2] == [20,22], hist)
    require(types[20] == {(full,full,0)}, types)
    require(types[22] == {(full,split,0),(split,full,0)}, types)
    require(hist[24] > 0, hist)
    print("Ten-point partition pairs after fixing row sizes:", seen)
    print("Strict labelled counts by UUU total:", dict(sorted(hist.items())))
    print("PASS. The first two scores are 20 and 22, with exactly the stated profiles.")


if __name__ == "__main__":
    run()
