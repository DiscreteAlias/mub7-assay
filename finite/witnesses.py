"""Small complete countermodels. The test oracle reads only explicit labels.
All pairs are unordered. Diagonal entries are ignored by the lemma.
"""
from itertools import combinations, permutations


def exhibit(n, label):
    return [''.join('.' if i==j else label(min(i,j), max(i,j))
                    for j in range(n)) for i in range(n)]


def examples():
    def wheel(i,j):  # cycle plus opposite matching
        return (j-i)%8 in (1,4,7)
    def split(i,j):
        return 'P' if i//4 == j//4 else ('D' if j-i==4 else 'U')
    return {
        'omit_a': exhibit(8,lambda i,j:'U'),
        'omit_b': exhibit(8,lambda i,j:'U' if wheel(i,j) else 'D'),
        'omit_c': exhibit(8,lambda i,j:'D'),
        'omit_d': exhibit(8,lambda i,j:'P' if (j-i)%8 in (1,2,6,7) else 'U'),
        'omit_e': exhibit(8,lambda i,j:'D' if i//3==j//3 else 'P'),
        'allow_f': exhibit(8,split),
        'threshold': exhibit(6,lambda i,j:'P' if i//3==j//3 else 'U')
    }


def inspect(rows):
    n = len(rows)
    if any(len(r)!=n for r in rows):
        raise ValueError('non-square')
    v = range(n)
    if any(rows[i][i]!='.' for i in v):
        raise ValueError('diagonal')
    if any(rows[i][j] != rows[j][i] or rows[i][j] not in ('D','P','U')
           for i,j in combinations(v,2)):
        raise ValueError('asymmetric or unknown edge')
    violations = set()
    # Direct ordered instances of the paper's implications, with no
    # assumption about the block or matching structure of the witness.
    for x,y,z in permutations(v,3):
        xy, yz, xz = rows[x][y], rows[y][z], rows[x][z]
        if xy==yz==xz=='U': violations.add('a')
        if xy==yz=='D' and xz!='D': violations.add('b')
        if xy==yz=='P' and xz=='U': violations.add('d')
        if xy==yz=='P' and xz=='D': violations.add('e')
        if xy=='D' and yz=='P' and xz=='U': violations.add('f')
    def fours(col):
        return [list(t) for t in combinations(v,4)
                if all(rows[i][j]==col for i,j in combinations(t,2))]
    if fours('D'): violations.add('c')
    return {'failed': sorted(violations), 'P_fours': fours('P')}


def orientation(name,rows):
    """A strict orientation witnessing (g) for the five countermodels."""
    def arrow(i,j):
        if name=='omit_d': return (j-i)%8 in (1,6)
        if name=='omit_e': return ((j//3)-(i//3))%3==1
        return False  # no P edges in the first three cases
    v = range(len(rows))
    edges = {(i,j) for i,j in permutations(v,2) if rows[i][j]=='P' and arrow(i,j)}
    for i,j in combinations(v,2):
        if ((i,j) in edges) + ((j,i) in edges) != int(rows[i][j]=='P'):
            raise ValueError('orientation misses or doubles an edge')
    if any((i,j) in edges and (j,k) in edges and (i,k) in edges
           for i,j,k in permutations(v,3)):
        raise ValueError('transitive P triangle')
    return [list(p) for p in sorted(edges)]


def verified():
    out = {}
    for name,rows in examples().items():
        obs = inspect(rows)
        goal = [] if name=='threshold' else [name[-1]]
        p4 = [[0,1,2,3],[4,5,6,7]] if name=='allow_f' else []
        if obs != {'failed':goal,'P_fours':p4}:
            raise ValueError((name,obs))
        out[name] = dict(matrix=rows, **obs)
        if name.startswith('omit_'):
            out[name]['oriented_P'] = orientation(name,rows)
    return out
