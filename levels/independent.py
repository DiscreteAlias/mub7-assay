"""A second calculation of the first two levels.

No imports from the Lean development or the earlier enumeration. For each
pair of degree distributions, enumerate tables of counts of edges by endpoint
degrees. These tables give a necessary relaxation. The published third
matching coefficient gives the score directly, with no defect formula.
Constructions below show attainment by counting actual three-rook placements.
"""
from collections import Counter, defaultdict
from itertools import combinations
import sys


def expect(p, detail):
    if not p:
        raise ValueError(detail)


def degrees(m):
    for t in range(m//3+1):
        for d in range((m-3*t)//2+1):
            yield (m-2*d-3*t, d, t)


def tables(r, c):
    """Fill the upper two rows with capacities and residual margins."""
    a,b,d = r
    e,f,g = c
    for x in range(min(a,e)+1):
        for y in range(max(0,a-x-a*g), min(a-x,a*f,2*f)+1):
            z = a-x-y
            if z > 3*g:
                continue
            for u in range(max(0,e-x-d*e),min(2*b,b*e,e-x)+1):
                lo = max(0, 2*b-u-b*g, 2*f-y-d*f, 2*b-u-3*g+z)
                hi = min(2*b-u, b*f, 2*f-y, d*g-3*g+z+2*b-u)
                for v in range(lo,hi+1):
                    w = 2*b-u-v
                    yield ((x,y,z),(u,v,w),(e-x-u,2*f-y-v,3*g-z-w))


def moments(m, r, c):
    # Twice and thrice powered degrees, over the vertices on both sides.
    m1 = sum((i+1)**2*(r[i]+c[i]) for i in range(3))
    f = sum((i+1)**3*(r[i]+c[i]) for i in range(3))
    return m**3 + 3*m*m + 4*m - (3*m+6)*m1 + 2*f


def search(m):
    """Das, Ghalavand and Ashrafi, arXiv:2107.04322, Thm 2.8."""
    bank = list(degrees(m))
    levels = defaultdict(set)
    total = 0
    for i,r in enumerate(bank):
        for c in bank[i:]:
            fixed = moments(m,r,c)
            # sum deg(u)*deg(v) over edges is at least m. On a truncated
            # run we would have to justify pruning. Here every table is used.
            for mat in tables(r,c):
                (a,b,d),(e,f,g),(h,i2,j) = mat
                m2 = a+2*b+3*d+2*e+4*f+6*g+3*h+6*i2+9*j
                val, rem = divmod(fixed + 6*m2, 6)
                expect(rem == 0 and val >= 0, (m,r,c,mat,val))
                total += 1
                levels[val].add((r,c,4*a+2*b+2*e+f))
    return total, [(u, levels[u]) for u in sorted(levels)[:2]]


def literal(points):
    expect(len(set(points)) == len(points), 'duplicate cell')
    r,c = (Counter(a) for a in zip(*points)) if points else (Counter(),Counter())
    expect(max([0,*r.values(),*c.values()]) <= 3, 'degree above three')
    return sum(i != j != k != i and x != y != z != x
               for ((i,x),(j,y),(k,z)) in combinations(points,3))


def ring(k):
    return {(i,(i+j)%k) for i in range(k) for j in range(3)}


def examples(n):
    # A family distinct from the Lean seed-and-union construction.
    if n < 3:
        return [[(i,i) for i in range(n)]]
    if n <= 6:
        low = [(i//3,i%3) for i in range(n)]
        high = [(i,i) for i in range(3)] + [(0,1),(0,2),(1,2)][:n-3]
        return low, high
    if n == 7:
        return ring(3)-{(2,1),(2,2)}, ring(3)-{(1,1),(2,2)}
    if n == 8:
        return ring(3)-{(2,2)}, ring(3)-{(2,2),(2,1)}|{(3,1)}
    k,r = divmod(n,3)
    if r == 0:
        a = ring(k)
        return a, (a-{(0,0)})|{(k,0)}
    if r == 1:
        a = ring(k)
        low = (a-{(0,0)})|{(0,k),(k,0)}
        if n == 10:
            return low, (a-{(0,0),(1,1)})|{(0,k),(1,k),(k,0)}
        return low, a|{(k,k)}
    a = ring(k+1)
    return a-{(0,0)}, (a-{(0,2),(k,0)})|{(k,2)}


def predicted(n):
    if n <= 8:
        return ([0],[0],[0],[0,1],[0,1],[0,1],[0,1],[2,3],[4,6])[n]
    r = n%3
    base,rem = divmod(n*(n*n-15*n+58) + (0,12*n-80,12*n-88)[r],6)
    expect(rem==0,'nonintegral')
    return [base,base+(2*(n-7),2 if n==10 else 4,1)[r]]


def profiles(n):
    k,r = divmod(n,3)
    a,b,c,d,e = (0,0,k),(1,1,k-1),(1,0,k),(0,2,k-1),(0,1,k)
    if r == 0:
        return [{(a,a,0)},{(b,a,0)}]
    if r == 1:
        return [{(c,c,0)}, {(d,c,0)} if n==10 else {(c,c,4)}]
    return [{(e,e,0)},{(e,e,1)}]


def controls():
    for board in ([(0,0)]*3,[(i,0) for i in range(4)]):
        try:
            literal(board)
        except ValueError:
            continue
        raise AssertionError('bad board accepted')
    expect(literal(ring(3))==6, 'full square')
    expect(literal(ring(3)|{(3,3)}) == 24, 'false runner-up at ten')
    expect(literal(examples(10)[1])==22,'ten must have a smaller runner-up')
    expect(literal(examples(11)[1])==34,'eleven must have gap one')


def run(limit):
    controls()
    print('n,minimum,second,gap,degree_tables')
    for m in range(limit+1):
        total, data = search(m)
        boards = examples(m)
        expect(all(len(u)==m for u in boards), ('size',m))
        a,b,c = [u for u,_ in data],list(map(literal,boards)),predicted(m)
        expect(a==b==c, (m,a,b,c))
        if m >= 9:
            expect([e for _,e in data] == profiles(m), ('profile',m,data))
        extra = [a[1],a[1]-a[0]] if len(a)>1 else ['','']
        print(m,a[0],*extra,total,sep=',',flush=True)


if __name__ == '__main__':
    run(int(sys.argv[1]) if len(sys.argv)>1 else 24)
