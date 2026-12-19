"""Read the names and axiom records of a lean4export 3.1 NDJSON file.
An optional negative control substitutes a proposition for its own proof.
"""
if not __debug__:
    raise SystemExit("Run with Python assertions enabled")
import hashlib,json,sys,contextlib
from pathlib import Path
def inspect(src, bad=None):
 src=Path(src)
 seen={0:''}
 statements=[]
 axioms=[]
 muts=0
 with src.open('rb') as source, (Path(bad).open('xb') if bad else contextlib.nullcontext()) as out:
  for line in source:
   d=json.loads(line)
   if 'in' in d:
    a=d.get('str',d.get('num'))
    z=seen[a['pre']]
    seen[d['in']]=(z+'.' if z else '')+str(a.get('str',a.get('i')))
   if 'axiom' in d:
    axioms.append(seen[d['axiom']['name']])
   if 'thm' in d:
    t=d['thm']
    name=seen[t['name']]
    if name.startswith(('Assay.','MUB7.','Ninth.')): statements.append(name)
    mutant={'levels':'Ninth.Levels.allOrders','ninth':'Ninth.uniqueCompletion'}.get(src.stem,'Assay.minimum')
    if bad and name==mutant:
     assert t['value']!=t['type']
     t['value']=t['type']
     line=(json.dumps(d,separators=(',',':'))+'\n').encode()
     muts+=1
   if out: out.write(line)
 required={
  'figure':['Figure.illustrated'],
  'graph':['Five.cover','reduced','hasFour','minimum','minEight','attained','excludeFour'],
  'equality':['equalityEight','matchingEight'],
  'witness':['Tests.drop'+c for c in 'ABCDE']+['Tests.sixEnough','Tests.withDPU'],
  'extremal':['extremalEight','sharpWithDPU']}
 if src.stem in required:
  assert {'Assay.'+n for n in required[src.stem]}<=set(statements)
 if src.stem in ('ninth','levels'):
  roots=Path(__file__).with_name(src.stem+'-roots.txt').read_text().split()
  assert len(roots)==len(set(roots))=={'ninth':28,'levels':27}[src.stem]
  assert set(roots)<=set(statements), set(roots)-set(statements)
 if bad: assert muts==1
 assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
 assert not any(x in seen.values() for x in ['sorryAx','Lean.ofReduceBool','MUB7.EdgeHyp','MUB7.no_DPU',"MUB7.no_DPU'",'MUB7.Sec5A.dpu_core','MUB7.mub7_unique'])
 return {'file':src.name,'sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'axioms':sorted(axioms),'local_theorems':statements,'changes_to_negative_control':muts}
if __name__=='__main__':
 print(json.dumps(inspect(*sys.argv[1:]),indent=2))
