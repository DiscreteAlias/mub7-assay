"""Exact finite audit of the three-rule bound. Python 3.10+, no packages.

Source of the rules: Yang, Liu, Li & Deng, arXiv:2612.23626v2, Thm 3.3.
This is abstract graph mathematics. An orientation picks one direction on
each P edge. Count vertex sets, not orderings. No DPU restriction.
"""
from collections import Counter
from itertools import combinations, permutations
from math import comb, factorial, prod


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def shapes(n, cap=5):
    """Nonincreasing P class sizes. A class of size >=6 already costs >=10."""
    if n == 0:
        yield ()
    for k in range(min(n,cap),0,-1):
        for rest in shapes(n-k,k):
            yield (k,)+rest


def columns(row):
    """Every partition into D classes, ordered by first use, at most one cell per row."""
    col, used = [], []
    def extend(i):
        if i == len(row):
            yield tuple(col)
            return
        r = row[i]
        for j,block in enumerate(used):
            if r not in block:
                block.add(r)
                col.append(j)
                yield from extend(i+1)
                col.pop()
                block.remove(r)
        col.append(len(used))
        used.append({r})
        yield from extend(i+1)
        used.pop()
        col.pop()
    yield from extend(0)


def tournaments(k):
    """Direct triple test on all labelled tournaments of order k."""
    pairs = list(combinations(range(k),2))
    triples = list(combinations(range(k),3))
    counts = Counter()
    for mask in range(1 << len(pairs)):
        arcs = {(b,a) if mask>>i & 1 else (a,b) for i,(a,b) in enumerate(pairs)}
        t = sum(any((a,b) in arcs and (a,c) in arcs for a,b,c in permutations(s))
                for s in triples)
        counts[t] += 1
    return min(counts),counts[min(counts)]


def census(n):
    opt = {k:tournaments(k) for k in range(1,6)}
    require(opt[5][0]==5 and opt[4]==(2,24), "tournament control")
    # U + T + 10 D/(n-3) >= choose(n,3)/14.
    # Both thresholds <=6. At n=9 a P class of size 5 might cost only 5,
    # so below we also include 5. Six vertices cost >=10 by averaging fives.
    result = Counter()
    tested = 0
    triples = list(combinations(range(n),3))
    for shape in shapes(n,5):
        row = tuple(i for i,k in enumerate(shape) for _ in range(k))
        t = sum(opt[k][0] for k in shape)
        ways = prod(opt[k][1] for k in shape)
        weight = factorial(n)//(prod(factorial(k) for k in shape) *
                                prod(factorial(k) for k in Counter(shape).values()))
        cross = [(a,b,c) for a,b,c in triples if row[a]!=row[b]!=row[c]!=row[a]]
        for col in columns(row):
            tested += 1
            u = sum(col[a]!=col[b]!=col[c]!=col[a] for a,b,c in cross)
            sizes = tuple(sorted(Counter(col).values(),reverse=True))
            d = sum(comb(k,4) for k in sizes)
            gap = 14*((n-3)*(u+t)+10*d) - (n-3)*comb(n,3)
            require(gap >= 0, (row,col,u,t,d))
            if gap == 0:
                if u:
                    target = (3,3,n-6)
                    require(shape==sizes==target, (shape,sizes))
                result[u,t,d] += weight*ways
    return tested,dict(sorted(result.items()))


def direct(groups, kind, arc):
    """Separate labelled controls. No equivalence or tournament formula assumed."""
    v = range(len(groups))
    u = t = d = 0
    for i,j,k in permutations(v,3):
        a,b,c = kind(i,j),kind(j,k),kind(i,k)
        require(a==kind(j,i) and a in 'PDU', 'alphabet or symmetry')
        require(not (a==b=='D' and c!='D'), '(b)')
        require(not (a==b=='P' and c=='U'), '(d)')
        require(not (a==b=='P' and c=='D'), '(e)')
        if a=='P':
            require(arc(i,j)!=arc(j,i),'orientation')
        if i<j<k:
            u += a==b==c=='U'
            if a==b==c=='P':
                t += any(arc(x,y) and arc(x,z) for x,y,z in permutations((i,j,k)))
    for S in combinations(v,4):
        d += all(kind(i,j)=='D' for i,j in combinations(S,2))
    return u,t,d


def controls():
    for n in (8,9):
        def label(i,j):
            return 'P' if i//3==j//3 else 'D' if i%3==j%3 else 'U'
        def arc(i,j):
            return (j-i)%3==1
        def flipped(i,j):
            return arc(i,j) ^ ({i,j}=={0,1})
        require(direct(range(n),label,arc)==(2*n-12,0,0),'grid')
        require(direct(range(n),label,flipped)==(2*n-12,1,0),'one reversed arc')
    def d4(i,j):
        return 'D' if i//4==j//4 else 'U'
    require(direct(range(8),d4,arc)==(0,0,2),'coefficient of D')
    # Two D triples and a D pair with P across, cyclically oriented by block.
    # Score zero, but P,P,D occurs. It must be rejected specifically by (e).
    def bad(i,j):
        return 'D' if i//3==j//3 else 'P'
    try:
        direct(range(8),bad,lambda i,j: (j//3-i//3)%3==1)
    except ValueError as e:
        require(str(e)=='(e)','wrong rejection')
    else:
        raise ValueError('accepted illegal PPD triangle')


if __name__ == '__main__':
    controls()
    print('Controls passed. Keys are (UUU, transitive P, D fours).')
    for n in (8,9):
        tests, counts = census(n)
        print(n,tests,'partition pairs after fixing P sizes. Labelled oriented equality counts:',counts)
