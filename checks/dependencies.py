"""Check the compiled dependency walk (AssayAudit.lean). No repository credentials required."""
if not __debug__:
    raise SystemExit("Run with Python assertions enabled")
from pathlib import Path
import re,sys,json
def read(p):
 counts={}; uses={}; axioms={}
 for line in Path(p).read_text().splitlines():
  if line.startswith('ROOT '):
   _,name,n=line.split()
   counts[name]=int(n);uses[name]=set();axioms[name]=set()
  if line.startswith(('USES ','AXIOM ')):
   what,name,dep=line.split(' ',2)
   (uses if what=='USES' else axioms)[name].add(dep)
 old='MUB7.mub7_unique';new=old+'_five';pure='Assay.minimum'
 assert set(counts)=={old,new,pure}
 for vals in axioms.values(): assert vals=={'propext','Quot.sound','Classical.choice'}
 def probe(a):
  return {x:x in a for x in [old,new,'MUB7.EdgeHyp','MUB7.EdgeHyp.hasPK4',
    'MUB7.no_DPU',"MUB7.no_DPU'",'MUB7.Sec5A.dpu_core','MUB7.P_orientation',
    'MUB7.no_PPD','MUB7.no_PPU','MUB7.no_UUU','MUB7.D_trans','MUB7.D_no_K4',
    'Assay.Five.cover','Assay.sharpLower','Assay.hasFour','Assay.excludeFour',
    *[f'MUB7.Sec5A.dpu_rel{i}' for i in range(1,5)]]}
 def clean(a):
  return not any(k in a for k in [old,'MUB7.EdgeHyp','MUB7.no_DPU',"MUB7.no_DPU'",'MUB7.Sec5A.dpu_core'])
 assert {'MUB7.no_DPU',"MUB7.no_DPU'",'MUB7.Sec5A.dpu_core','MUB7.EdgeHyp.hasPK4'}<=uses[old]
 assert clean(uses[new]) and clean(uses[pure])
 assert {'Assay.hasFour','Assay.excludeFour','Assay.Five.cover','MUB7.P_orientation','MUB7.no_PPD'}<=uses[new]
 assert 'Assay.Five.cover' in uses[pure]
 shared={f'MUB7.Sec5A.dpu_rel{i}' for i in range(1,5)}
 assert shared<=uses[new] and shared<=uses[old]
 assert 'MUB7.Sec5A.dpu_petData' in uses[old] and 'MUB7.Sec5A.dpu_petData' not in uses[new]
 positive=set(uses[new])|{'MUB7.no_DPU'}
 assert not clean(positive)
 return dict(declarations=counts,axioms={k:sorted(v) for k,v in axioms.items()},
   reachable={k:probe(v) for k,v in uses.items()},
   removed_named_theorems=sorted(k for k in uses[old]-uses[new] if k.startswith("MUB7.") and "dpu" in k.lower()),
   contamination_control=True)
if __name__=='__main__':print(json.dumps(read(sys.argv[1]),indent=2))
