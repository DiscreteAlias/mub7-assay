#!/usr/bin/env bash
# Use the pinned release's bin/ on PATH inside a disposable environment.
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:-}" in ""|--negative) ;; *) echo 'Usage: check-evidence.sh [--negative]' >&2; exit 2;; esac
test "$#" -le 1
unset PYTHONOPTIMIZE
ulimit -c 0
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
for tool in lean leanchecker leanchecker-paranoid lean4lean nanoda_bin con-leche con-ron gzip; do
    command -v "$tool" >/dev/null || { echo "Missing $tool on PATH" >&2; exit 1; }
done
lean --version | grep -F '97c12b4b3a30da846df0acb6ea9bedffa21428ea'
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 -B checks/verify.py
for part in graph witness equality extremal figure; do
    echo "Replaying $part"
    gzip -dc "exports/$part.ndjson.gz" > "$work/$part.ndjson"
    python3 -B checks/export.py "$work/$part.ndjson" > "$work/$part.json"
    cmp "$work/$part.json" "audit/$part-export.json"
    python3 -B checks/replay.py "$work/$part.ndjson" "$work/$part-kernels.json"
done
echo 'All six binaries accepted all five valid exports.'
if [[ ${1:-} == --negative ]]; then
    echo 'Running the fixed negative control. Some checkers may abort.'
    python3 -B checks/export.py "$work/graph.ndjson" "$work/invalid.ndjson" > "$work/mutation.json"
    python3 -B - "$work/invalid.ndjson" <<'PYTHON'
import hashlib, json, sys
with open(sys.argv[1], "rb") as changed, open("audit/negative-kernels.json") as receipt:
    assert hashlib.file_digest(changed, "sha256").hexdigest() == json.load(receipt)["sha256"]
PYTHON
    python3 -B checks/replay.py "$work/invalid.ndjson" "$work/negative.json" --expect-rejection
    echo 'No checker accepted the corrupted proof.'
fi
