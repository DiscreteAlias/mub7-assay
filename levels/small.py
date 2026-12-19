"""Enumerate representatives from the old partition generators through eight.
The list of class signatures is a conjecture until the Lean check passes.
"""
import sys
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'missing-ninth'))
from four import columns, shapes


def lookup(n):
    profiles = defaultdict(dict)
    for r in shapes(n, 3):
        row = tuple(i for i,k in enumerate(r) for _ in range(k))
        free = [s for s in combinations(range(n),3) if len({row[i] for i in s}) == 3]
        for col in columns(row):
            c = tuple(sorted(Counter(col).values(), reverse=True))
            if c > r:
                continue
            u = sum(col[i] != col[j] != col[k] != col[i] for i,j,k in free)
            a = sum((3-r[row[i]])*(3-col.count(col[i])) for i in range(n))
            profiles[u].setdefault((r, c, a), (row,col))
    return [(u,profiles[u]) for u in sorted(profiles)[:2]]


def lean_table():
    rows = []
    for n in range(9):
        for j,(u,d) in enumerate(lookup(n)):
            vals = [f'({r.count(2)},{r.count(3)},{c.count(2)},{c.count(3)},{h})'
                    for r,c,h in sorted(d)]
            rows.append(f'  | {n}, {str(bool(j)).lower()} => [' + ','.join(vals)+']')
    return '\n'.join(rows)


if __name__ == '__main__':
    print(lean_table())
