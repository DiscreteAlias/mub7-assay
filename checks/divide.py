"""Cap peak memory by placing the expensive certificate in its own Lean module."""
from pathlib import Path
import sys,re
d=Path(sys.argv[1])
p=d/'MUB7Petrescu.lean';s=p.read_text()
i=s.index('namespace Quint\n');j=s.index('namespace Six\n',i)
# Subsequent modules need the named local helpers of the first part.
pre=s[:i];mid=s[i:j];post=s[j:]
header='open Matrix\nnamespace MUB7\n'+pre[pre.index("section DoubleLayers\n"):pre.index('private noncomputable def invertEntries')]
header+="variable {I J C x y z m n : ZMod 7}\n"
tail='\nend DoubleLayers\nend MUB7\n'
pre=re.sub(r'(?m)^((?:@\[[^\n]+?\] )?)private ',r'\1',pre)
(d/'MUB7PetFirst.lean').write_text(pre+tail)
mid=mid.replace('private lemma no_five_five ','lemma no_five_five ')
(d/'MUB7PetFive.lean').write_text('import MUB7PetFirst\n'+header+mid+tail)
p.write_text('import MUB7PetFive\n'+header+post)
