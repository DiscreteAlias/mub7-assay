#!/usr/bin/env bash
# Replay the release or check a fresh Lake export of the same theorem list.
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:-}" in ""|--negative|--build) ;; *) echo 'Usage: levels.sh [--negative|--build]' >&2; exit 2;; esac
test "$#" -le 1
unset PYTHONOPTIMIZE
ulimit -c 0
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
for tool in lean leanchecker leanchecker-paranoid lean4lean nanoda_bin con-leche con-ron gzip; do
    command -v "$tool" >/dev/null || { echo "Missing $tool on PATH" >&2; exit 1; }
done
lean --version | grep -F '97c12b4b3a30da846df0acb6ea9bedffa21428ea'
python3 -B checks/levels.py --receipts
if [[ ${1:-} == --build ]]; then
    lake build Levels
    mapfile -t roots < checks/levels-roots.txt
    work=${OUT:-out/levels}
    mkdir -p "$(dirname "$work")"
    mkdir "$work"
    lake env leanexport Levels -- "${roots[@]}" > "$work/levels.ndjson"
else
    work=$(mktemp -d)
    trap 'rm -rf "$work"' EXIT
    gzip -dc exports/levels.ndjson.gz > "$work/levels.ndjson"
fi
python3 -B checks/export.py "$work/levels.ndjson" > "$work/levels.json"
if cmp -s "$work/levels.json" audit/levels-export.json; then
    echo 'The uncompressed export matches the recorded SHA-256.'
else
    echo 'Different export bytes. Checking the required roots, axioms and proof terms.' >&2
    if [[ ${1:-} != --build || ${STRICT_BYTES:-0} == 1 ]]; then exit 1; fi
fi
python3 -B checks/replay.py "$work/levels.ndjson" "$work/levels-kernels.json"
echo 'Six binaries accepted the all-order export.'
if [[ ${1:-} == --negative ]]; then
    echo 'Replacing the proof of Ninth.Levels.allOrders with the proposition itself.'
    python3 -B checks/export.py "$work/levels.ndjson" "$work/invalid.ndjson" > "$work/mutation.json"
    python3 -B - "$work/invalid.ndjson" <<'PY'
import hashlib, json, sys
with open(sys.argv[1], "rb") as bad, open("audit/levels-negative.json") as log:
    assert hashlib.file_digest(bad, "sha256").hexdigest() == json.load(log)["sha256"]
PY
    python3 -B checks/replay.py "$work/invalid.ndjson" "$work/rejected.json" --expect-rejection
    echo 'No checker accepted the changed proof. Nonzero exits may include aborts.'
fi
