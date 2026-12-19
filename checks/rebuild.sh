#!/usr/bin/env bash
# Run only in an isolated, disposable environment, from the extracted directory.
# Requires Git, elan, Python 3.11+, a C toolchain and network access for upstream.
set -euo pipefail
unset PYTHONOPTIMIZE
ulimit -c 0
kit=$(cd "$(dirname "$0")/.." && pwd)
mode=${1:-graph}
[[ "$mode" = graph || "$mode" = full || "$mode" = original ]] || exit 2
target=${2:-"$PWD/rebuild-$mode"}
mkdir "$target"
cd "$target"
git clone https://github.com/OIerYangJZ/mub7-uniqueness-lean.git upstream
cd upstream
git checkout --detach 927e6c4dd6c1b82b15e8364aae1c2ae375ad5cb0
test "$(git rev-parse HEAD)" = 927e6c4dd6c1b82b15e8364aae1c2ae375ad5cb0
python3 -B "$kit/checks/upstream.py" . original
cmp "$kit/proof/MUB7Graph.lean" MUB7Graph.lean
cmp "$kit/lean-toolchain" lean-toolchain
cp "$kit"/proof/Assay*.lean .
echo '303a150186d45a3d5e46b9e4fbbf6ef6f33d8e1b9b046112155f8a55331c455d  AssaySpec.lean' | sha256sum -c -
if [[ "$mode" = full ]]; then
 python3 "$kit/checks/split_table.py" .
 python3 "$kit/checks/divide.py" .
 python3 -B "$kit/checks/upstream.py" . full
fi
export LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=0
lake exe cache get
lake env lean --version
mkdir -p .lake/build/lib/lean ../out
obj=$PWD/.lake/build/lib/lean
compile() { lake env lean -j1 -DElab.async=false -o "$obj/$1.olean" "$1.lean"; }
compile MUB7Graph
for f in AssaySpec AssayCover AssaySharp AssayOrientation AssayWitness AssayEquality AssayExtremal; do compile "$f"; done
compile AssayFigure > ../out/figure-check.txt
grep '^\["' ../out/figure-check.txt | cmp - <(head -n 1 "$kit/audit/figure-check.txt")
lake env lean -j2 AssayGraphCheck.lean > ../out/graph-check.txt
lake env bash "$kit/checks/exports.sh" ../out/exports
if [[ "$mode" = graph ]]; then exit 0; fi
python3 - <<'PY' > ../out/build-order
import re,graphlib,pathlib
d={p.stem:set(re.findall(r'^import (MUB7\w*)',p.read_text(),re.M)) for p in pathlib.Path().glob('MUB7*.lean')}
for f in graphlib.TopologicalSorter(d).static_order():
 if f!='MUB7Graph': print(f)
PY
while read -r f; do compile "$f"; done < ../out/build-order
compile AssayIsolated
lake env leanchecker --verbose AssayIsolated
lake env leanchecker-paranoid --verbose AssayIsolated
compile AssayBridge
lake env leanchecker --verbose AssayBridge
lake env leanchecker-paranoid --verbose AssayBridge
lake env lean -j2 AssayAudit.lean | tee ../out/dependencies.txt
python3 "$kit/checks/dependencies.py" ../out/dependencies.txt > ../out/comparison.json
