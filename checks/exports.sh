#!/usr/bin/env bash
# Call inside the Lean search path for the compiled modules. Give a new output folder.
set -euo pipefail
unset PYTHONOPTIMIZE
ulimit -c 0
kit=$(cd "$(dirname "$0")/.." && pwd)
mkdir "$1"
out=$(cd "$1" && pwd)
leanexport AssayOrientation -- Assay.Five.cover Assay.reduced Assay.hasFour \
    Assay.minimum Assay.minEight Assay.attained Assay.excludeFour > "$out/graph.ndjson"
leanexport AssayWitness -- Assay.Tests.dropA Assay.Tests.dropB Assay.Tests.dropC \
    Assay.Tests.dropD Assay.Tests.dropE Assay.Tests.withDPU Assay.Tests.sixEnough > "$out/witness.ndjson"
leanexport AssayEquality -- Assay.equalityEight Assay.matchingEight > "$out/equality.ndjson"
leanexport AssayExtremal -- Assay.extremalEight Assay.sharpWithDPU > "$out/extremal.ndjson"
leanexport AssayFigure -- Assay.Figure.illustrated > "$out/figure.ndjson"
for part in graph witness equality extremal figure; do
    python3 -B "$kit/checks/export.py" "$out/$part.ndjson" > "$out/$part.json"
    if cmp -s "$kit/audit/$part-export.json" "$out/$part.json"; then
        echo "$part matches the recorded export byte for byte."
    else
        echo "$part differs from the recorded bytes. Checking named roots, axioms and proof terms." >&2
        if [[ ${STRICT_BYTES:-0} == 1 ]]; then exit 1; fi
    fi
    python3 -B "$kit/checks/replay.py" "$out/$part.ndjson" "$out/$part-kernels.json"
done
