"""Lower peak RAM for a finite table proof in upstream MUB7Petrescu.lean.
Use only on a fresh working copy. The local table definitions and lemma are moved to separate modules.
Internal definitions lose private visibility. The mathematical predicates are unchanged.
"""
if not __debug__:
    raise SystemExit("Run with Python assertions enabled")
from pathlib import Path
import sys, hashlib
p=Path(sys.argv[1])/'MUB7Petrescu.lean'
s=p.read_text()
assert hashlib.sha256(p.read_bytes()).hexdigest()=='9b055a32f2472f1a9c7a5d2e18d95c5813303a803eae528fe3b12aeef4c19f66'
i=s.index('set_option maxHeartbeats 30000000 in\nset_option maxRecDepth 4096 in\nprivate lemma valid_table')
j=s.index('\n\nprivate lemma exists_fits',i)
old=s[i:j]
assert old.count('decide +kernel')==1 and 'Fin 5' in old
parts=[]
for k in range(5):
 parts.append(old.replace('valid_table : ∀ a b c d e',f'valid_table_case{k} : ∀ b c d e').replace('![a,b,c,d,e]',f'![{k},b,c,d,e]'))
parts.append(old.replace('by decide +kernel','by\n  intro a\n  fin_cases a\n'+'\n'.join(f'  · exact valid_table_case{k}' for k in range(5))))
s=s[:i]+'\n\n'.join(parts)+s[j:]
d=p.parent
start=s.index('namespace Quint\n')
end=s.index('private lemma exists_fits (x : Fin 5',start)
part=s[start:end]
assert 'valid_table_case4' in part
# Export just the isolated initial table definitions, keeping the finite proof helpers local.
part=part.replace('private def ', 'def ').replace('private lemma valid_table :', 'lemma valid_table :')
a='import MUB7UnitLift\nopen Matrix Finset\nnamespace MUB7\n\n'
p.write_text('import MUB7QuintTable\n'+s[:start]+'namespace Quint\nvariable {α : Type} [LinearOrder α]\n\n'+s[end:])
# Bound peak memory by checking the five independent reduction proofs in fresh Lean processes.
st=part.index('set_option maxHeartbeats 30000000')
header=part[:st].replace('private instance','instance')
footer='\nend MUB7.Quint\n'
(d/'MUB7QuintDefs.lean').write_text(a+header+'\nend Quint\nend MUB7\n')
pieces=part[st:].split('set_option maxHeartbeats 30000000 in\n')[1:]
assert len(pieces)==6
for i,b in enumerate(pieces):
 name=f'MUB7QuintCase{i}.lean' if i<5 else 'MUB7QuintTable.lean'
 m='import MUB7QuintDefs\n' if i<5 else ''.join(f'import MUB7QuintCase{j}\n' for j in range(5))
 (d/name).write_text(m+'open Matrix Finset\nnamespace MUB7.Quint\nset_option maxHeartbeats 30000000 in\n'+b.replace('private lemma ', 'lemma ')+footer)
