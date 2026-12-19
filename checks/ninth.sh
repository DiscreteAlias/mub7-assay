#!/usr/bin/env bash
# Replay the release or check a fresh Lake export of the same theorem list.
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:-}" in ""|--negative|--build) ;; *) echo 'Usage: ninth.sh [--negative|--build]' >&2; exit 2;; esac
test "$#" -le 1
unset PYTHONOPTIMIZE
ulimit -c 0
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
for tool in lean leanchecker leanchecker-paranoid lean4lean nanoda_bin con-leche con-ron gzip; do
    command -v "$tool" >/dev/null || { echo "Missing $tool on PATH" >&2; exit 1; }
done
lean --version | grep -F '97c12b4b3a30da846df0acb6ea9bedffa21428ea'
python3 -B checks/ninth.py --receipts
if [[ ${1:-} == --build ]]; then
    lake build Ninth
    mapfile -t roots < checks/ninth-roots.txt
    work=${OUT:-out/ninth}
    mkdir -p "$(dirname "$work")"
    mkdir "$work"
    lake env leanexport Ninth -- "${roots[@]}" > "$work/ninth.ndjson"
else
    work=$(mktemp -d)
    trap 'rm -rf "$work"' EXIT
    gzip -dc exports/ninth.ndjson.gz > "$work/ninth.ndjson"
fi
python3 -B checks/export.py "$work/ninth.ndjson" > "$work/ninth.json"
if cmp -s "$work/ninth.json" audit/ninth-export.json; then
    echo 'The uncompressed export matches the recorded SHA-256.'
else
    echo 'Different export bytes. Checking the required roots, axioms and proof terms.' >&2
    if [[ ${1:-} != --build || ${STRICT_BYTES:-0} == 1 ]]; then exit 1; fi
fi
python3 -B checks/replay.py "$work/ninth.ndjson" "$work/ninth-kernels.json"
echo 'Six binaries accepted the Missing Ninth export.'
if [[ ${1:-} == --negative ]]; then
    echo 'Replacing the proof of Ninth.uniqueCompletion with the proposition itself.'
    python3 -B checks/export.py "$work/ninth.ndjson" "$work/invalid.ndjson" > "$work/mutation.json"
    python3 -B - "$work/invalid.ndjson" <<'PY'
import hashlib, json, sys
with open(sys.argv[1], "rb") as bad, open("audit/ninth-negative.json") as log:
    assert hashlib.file_digest(bad, "sha256").hexdigest() == json.load(log)["sha256"]
PY
    python3 -B checks/replay.py "$work/invalid.ndjson" "$work/rejected.json" --expect-rejection
    echo 'No checker accepted the changed proof. Nonzero exits may include aborts.'
fi
