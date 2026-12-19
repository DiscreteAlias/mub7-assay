"""Compare sets of labelled graphs, preserving every individual coloring.
Encoding uses the pairs (a,b), a<b, sorted by b then a. D means a cross match.
"""
from itertools import combinations, permutations
from collections import Counter
from math import comb,factorial
from hashlib import sha256
import json
import triangles

def expected():
    graphs=set()
    vertices=range(8)
    for other in combinations(range(1,8),3):
        left=(0,)+other
        right=tuple(v for v in vertices if v not in left)
        for k in range(5):
            for domain in combinations(left,k):
                for codomain in permutations(right,k):
                    m=dict(zip(domain,codomain))
                    def label(a,b):
                        if (a in left)==(b in left):return 'P'
                        if m.get(a)==b or m.get(b)==a:return 'D'
                        return 'U'
                    g=''.join(label(a,b) for b in vertices for a in range(b))
                    assert g not in graphs
                    graphs.add(g)
    return graphs

def compare():
    actual=set()
    def record(k,hasDPU,g):
        if k==2:
            assert g not in actual
            assert ('D' in g)==hasDPU
            actual.add(g)
    full=triangles.census(8,record)
    model=expected()
    hist=dict(sorted(Counter(g.count("D") for g in model).items()))
    assert hist=={k:35*comb(4,k)**2*factorial(k) for k in range(5)}
    assert actual==model and min(k for k,b in full)==2
    assert len(model)==7315 and sum(full.values())==16452
    return {'n':8,'all':sum(full.values()),'attaining':len(model),
            'with_f':hist[0],'without_f':len(model)-hist[0],
            'by_number_of_D_edges':hist,
            'sha256_sorted_words_each_ending_in_LF':sha256(''.join(x+'\n' for x in sorted(model)).encode()).hexdigest()}
if __name__=='__main__':print(json.dumps(compare(),indent=2))
