"""Run with python3 replay.py from the extracted directory. Python 3.10+."""
import json
from collections import Counter
from math import comb, factorial
from pathlib import Path

import partitions
import triangles
import witnesses


def formula(n):
    """Labelled colourings by (# of P fours, violates f), n >= 7.
    For the count by families see the accompanying note.
    """
    if n<7:
        raise ValueError('the two-D cover is possible below seven')
    cnt = Counter()
    cnt[comb(n,4), False] = 1
    # Exactly two P blocks, including a singleton as a possible block.
    for a in range(1,1+n//2):
        b = n-a
        split = comb(n,a)//(2 if a==b else 1)
        k4 = comb(a,4)+comb(b,4)
        matched = sum(comb(a,k)*comb(b,k)*factorial(k) for k in range(1,a+1))
        cnt[k4,False] += split
        cnt[k4,True] += split*matched
    # One large P block, plus two or three singleton P blocks.
    for r in (2,3):
        cnt[comb(n-r,4),False] += comb(n,r)
        if r==2:
            cnt[comb(n-r,4),True] += comb(n,r)*(n-r)
    return dict(cnt)


def evaluate():
    tables = {}
    for n in (6,7,8):
        first = partitions.census(n)
        second = triangles.census(n)
        if first != second or (n>=7 and first!=formula(n)):
            raise ValueError(('mismatch',n,first,second))
        rows = sorted({k for k,flag in first})
        if min(rows) != {6:0,7:1,8:2}[n]:
            raise ValueError(('minimum',n))
        tables[str(n)] = {
            'total':sum(first.values()),
            'satisfying_f':sum(count for (k,flag),count in first.items() if not flag),
            'min_P_fours':min(rows),
            'by_P_fours':{str(k):{'f_holds':first.get((k,False),0),
                                 'f_fails':first.get((k,True),0)} for k in rows}}
    return {'census':tables,'witnesses':witnesses.verified()}


def main():
    result=evaluate()
    expected=json.loads(Path(__file__).with_name('certificate.json').read_text())
    if result!=expected:
        raise SystemExit('Failed. Recomputed data differ from the supplied certificate.')
    for n,row in result['census'].items():
        print(f"n={n}   total={row['total']}   with f={row['satisfying_f']}   "
              f"minimum P fours={row['min_P_fours']}")
    print('PASS. Two enumerations agree for 6, 7, 8. Formula matches for 7 and 8.')
    print('PASS. Five single-rule deletions, five orientations, two sharp cases.')


if __name__=='__main__':
    main()
