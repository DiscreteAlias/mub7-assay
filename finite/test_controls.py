"""Perturb the receipt and inputs to check rejection, without editing the source."""
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
import witnesses


class Tests(unittest.TestCase):
    def test_asymmetry(self):
        changed = witnesses.examples()['allow_f']
        changed[0] = '.D' + changed[0][2:]
        with self.assertRaises(ValueError):
            witnesses.inspect(changed)

    def test_out_of_alphabet(self):
        changed = witnesses.examples()['threshold']
        changed[0] = '.X' + changed[0][2:]
        changed[1] = 'X' + changed[1][1:]
        with self.assertRaises(ValueError):
            witnesses.inspect(changed)

    def test_dpu_without_losing_the_conclusion(self):
        for key,expected in [('allow_f',['f']),('threshold',[])]:
            self.assertEqual(witnesses.inspect(witnesses.examples()[key])['failed'],expected)
        m = [r.replace('D','U') for r in witnesses.examples()['allow_f']]
        self.assertEqual(witnesses.inspect(m),{'failed':[],'P_fours':[[0,1,2,3],[4,5,6,7]]})

    def test_false_tally(self):
        with tempfile.TemporaryDirectory() as td:
            dest = Path(td)
            src = Path(__file__).resolve().parent
            for p in src.glob('*.py'):
                shutil.copyfile(p,dest/p.name)
            record = json.loads((src/'certificate.json').read_text())
            record['census']['8']['total'] += 1
            (dest/'certificate.json').write_text(json.dumps(record))
            bad = subprocess.run([sys.executable,'replay.py'],cwd=dest,capture_output=True,text=True)
            self.assertNotEqual(bad.returncode,0)
            self.assertIn('Recomputed data differ',bad.stderr)


if __name__=='__main__':
    unittest.main()
