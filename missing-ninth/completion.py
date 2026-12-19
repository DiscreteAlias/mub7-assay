"""Compare actual graphs at equality. Python 3.10+, no imports from four.py.

First search eight vertices by unrestricted labelled partitions with blocks
of size at most three, filtering for UUU=4. Independently generate every full
oriented 3x3 board, erase label 8, and test injectivity and set equality.
Vertex labels are 0..7 or 0..8. Edge {i,j}, i<j, occupies two bits at offset
2*(j*(j-1)//2+i). Codes U,D,P(i->j),P(j->i) are 0,1,2,3.
"""
from itertools import combinations, permutations, product
from hashlib import sha256


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def partitions(items):
    if not items:
        yield ()
        return
    a,*rest=items
    for k in range(min(2,len(rest))+1):
        for b in combinations(rest,k):
            for tail in partitions([i for i in rest if i not in b]):
                yield ((a,)+b,)+tail


def bit(i,j):
    a,b=sorted((i,j))
    return 1 << (b*(b-1)//2+a)


def mask(part):
    return sum(bit(i,j) for group in part for i,j in combinations(group,2))


def paircode(i,j,code):
    return code << (2*(bit(i,j).bit_length()-1))


def dcode(part):
    return sum(paircode(i,j,1) for group in part for i,j in combinations(group,2))


def orientations(part):
    # On three vertices the only legal tournaments are directed cycles.
    options=[]
    for group in part:
        if len(group)==1:
            continue
        arcs = list(zip(group,group[1:]+group[:1])) if len(group)==3 else [group]
        options.append([sum(paircode(i,j,2+int((i>j)^reverse)) for i,j in arcs)
                        for reverse in (False,True)])
    for choices in product(*options):
        yield sum(choices)


def search():
    triple = [mask([g]) for g in combinations(range(8),3)]
    parts = [(mask(part),part) for part in partitions(list(range(8)))]
    hits=set()
    # If there are m non-U edges then at least 56-6m triples are UUU.
    # m<=8 cannot attain four. This needs no structural description of equality.
    for p,rows in parts:
        candidates=[t for t in triple if not t&p]
        for d,cols in parts:
            if p&d or (p|d).bit_count()<9:
                continue
            if sum(not (t&d) for t in candidates)!=4:
                continue
            base=dcode(cols)
            for flags in orientations(rows):
                hits.add(base|flags)
    return hits


def erase():
    seen={}
    # Fix row and column symmetries by ordering their least vertex labels.
    # Equivalently put 0 in the corner and sort the other two rows and columns by minima.
    for tail in permutations(range(1,9)):
        grid=(0,)+tail
        if min(grid[3:6])>min(grid[6:]) or min(grid[1::3])>min(grid[2::3]):
            continue
        cols=[grid[j::3] for j in range(3)]
        rows=[grid[j:j+3] for j in (0,3,6)]
        base=dcode(cols)
        for flags in orientations(rows):
            full=base|flags
            short=full & ((1<<56)-1)
            check(short not in seen,'two completions')
            seen[short]=full
    return seen


if __name__=='__main__':
    raw=search()
    ext=erase()
    check(raw==ext.keys() and len(raw)==80640,'mismatched labelled sets')
    # Adversarial control: a duplicate plus an omission preserves the total.
    a,b=sorted(raw)[:2]
    corrupted=list(raw-{a})+[b]
    check(len(corrupted)==len(raw) and set(corrupted)!=ext.keys(),'count-only check')
    print('Equal sets, uniquely completed:',len(raw))
    print('SHA256 of sorted 7-byte big-endian encodings:',
          sha256(b''.join(i.to_bytes(7,'big') for i in sorted(raw))).hexdigest())
