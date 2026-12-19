"""First route. Enumerate pairs of partitions of labelled vertices, up to n=8.
Uses only Python's standard library. One canonical ordering for the blocks of
each partition. No quotient by vertex permutations or interchange of colours.
"""
from collections import Counter
from itertools import combinations
from math import comb


def blocks(n, cap):
    """Insert the next element into an old block or start one new block."""
    groups = []
    def visit(v):
        if v == n:
            yield tuple(tuple(g) for g in groups)
            return
        for j in range(len(groups)):
            if len(groups[j]) < cap:
                groups[j].append(v)
                yield from visit(v+1)
                groups[j].pop()
        groups.append([v])
        yield from visit(v+1)
        groups.pop()
    yield from visit(0)


def census(n):
    bit = {e: 1 << i for i,e in enumerate(combinations(range(n),2))}
    triangles = [sum(bit[e] for e in combinations(tri,2))
                 for tri in combinations(range(n),3)]
    def describe(groups):
        edges = sum(bit[e] for g in groups for e in combinations(g,2))
        free = sum(1 << i for i,t in enumerate(triangles) if not t & edges)
        mixed_candidates = sum(1 << v for g in groups if len(g)>1 for v in g)
        return edges, free, mixed_candidates

    ds = [describe(b) for b in blocks(n,3)]
    counts = Counter()
    for ps in blocks(n,n):
        p, independent, at_p = describe(ps)
        k4 = sum(comb(len(b),4) for b in ps)
        for d, separate, at_d in ds:
            if p & d:             # two colours on a pair
                continue
            if independent & separate:   # all three pairs are U
                continue
            # Under transitivity of both colours, a mixed vertex
            # witnesses DPU. Never use this as a rejection rule.
            counts[(k4, bool(at_p & at_d))] += 1
    return dict(counts)


if __name__ == "__main__":
    for n in (6,7,8):
        found = census(n)
        print(n, sum(found.values()), sorted(found.items()))
