"""Positive control from the seven standard quadratic MUBs plus I.
Compare the paper's §2 conventions. No libraries or numeric approximations.
Equality of integer sums of seventh roots is equality after taking out
a multiple of 1+x+...+x^6, the seventh cyclotomic polynomial.

The nonstandard graph hypotheses must NOT all be imposed on this control.
"""
from collections import Counter
from itertools import product,combinations

F = range(7)
AA = range(1,7)


def vec(exponents):
    hist=Counter(i%7 for i in exponents)
    return tuple(hist[i] for i in F)


def reduce7(v):
    return tuple(v[i]-v[6] for i in range(6))


def product7(v,w):
    return tuple(sum(v[i]*w[(k-i)%7] for i in F) for k in F)


def std7():
    return [[[ (a*x*x+j*x)%7 for j in F] for x in F] for a in F]


def between(first,second):
    return [[vec(second[k][j]-first[k][i] for k in F)
             for j in F] for i in F]


def inspect(bases):
    if len(bases)!=7 or any(len(m)!=7 or any(len(row)!=7 for row in m) for m in bases):
        raise ValueError('shape')
    if any(type(x)!=int or x not in F for m in bases for r in m for x in r):
        raise ValueError('phase')
    for b in bases:
        gram=between(b,b)
        for i,j in product(F,repeat=2):
            if reduce7(gram[i][j])!=(7*int(i==j),0,0,0,0,0):
                raise ValueError('orthogonality')
    total=Counter()
    for a,b in combinations(range(-1,7),2):
        if a<0:
            # The omitted positive scalar cancels in the cross-ratio.
            mat=[[vec([e]) for e in row] for row in bases[b]]
            target=1
        else:
            mat=between(bases[a],bases[b])
            target=7
        for row in mat:
            for z in row:
                bar=tuple(z[-k] for k in F)
                if reduce7(product7(z,bar))!=(target,0,0,0,0,0):
                    raise ValueError('unbiasedness')
        for i,j in product(AA, repeat=2):
            top=reduce7(product7(mat[i][j],mat[0][0]))
            bottom=product7(mat[i][0],mat[0][j])
            # Division-free test. Multiplication by a root cyclically rotates
            # the coefficient vector before reduction.
            hits=[e for e in F if reduce7(bottom[-e:]+bottom[:-e])==top]
            if len(hits)!=1:
                raise ValueError('not a unique seventh root')
            total[hits[0]]+=1
    return dict(sorted(total.items()))


def main():
    got=inspect(std7())
    if got!={i:168 for i in AA}:
        raise ValueError(got)
    print('Standard example. 28 basis pairs, 1,372 overlap entries.')
    print('1,008 interior dephased entries by exponent',got)
    for error in ['orthogonality','unbiasedness']:
        b=std7()
        if error=='orthogonality': b[1][0][0]=1
        else: b[1]=b[0]
        try: inspect(b)
        except ValueError as exc:
            if str(exc)!=error: raise
        else: raise ValueError('bad control passed')
    print('Single phase change and duplicate basis rejected.')


if __name__=='__main__':
    main()
