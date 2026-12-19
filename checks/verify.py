"""Offline consistency checks. Kernel replay is a separate command."""
import gzip
import hashlib
import json
import subprocess
import sys
from pathlib import Path

if not __debug__ or sys.version_info < (3, 11):
    raise SystemExit("Use Python 3.11 or newer with assertions enabled")

import figure

ROOT = Path(__file__).resolve().parents[1]
PARTS = ("graph", "witness", "equality", "extremal", "figure")
CHECKERS = ("leanchecker", "leanchecker-paranoid", "lean4lean", "nanoda_bin",
            "con-leche", "con-ron")


def sha(path, opener=open):
    with opener(ROOT / path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def read(path):
    return json.loads((ROOT / path).read_text())


def run(*args):
    return subprocess.check_output([sys.executable, "-B", *args], cwd=ROOT, text=True)


def manifest():
    listed = set()
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        digest, path = line.split("  ", 1)
        assert path not in listed and sha(path) == digest, path
        listed.add(path)
    for folder in ("assets", "audit", "exports", "finite", "proof", "missing-ninth", "levels"):
        for path in (ROOT / folder).rglob("*"):
            if path.is_file() and "__pycache__" not in path.parts:
                assert path.relative_to(ROOT).as_posix() in listed, path
    assert {"docs/MUB7-Assay.pdf", "lean-toolchain", "lakefile.toml", "lake-manifest.json"} <= listed
    src = read("audit/sources.json")
    assert (ROOT / "lean-toolchain").read_text().strip() == src["toolchain"]
    pins = {p["name"]: p["rev"] for p in read("lake-manifest.json")["packages"]}
    assert pins == src["dependencies"]
    for path in (ROOT / "proof").glob("*.lean"):
        assert sha(path) == src["compiled_source_files"][path.name], path
    assert sha("proof/MUB7Graph.lean") == src["original_files"]["MUB7Graph.lean"]
    assert sha("proof/AssaySpec.lean") == src["statement_sha256"]
    print(f"Verified {len(listed)} digests, including the statement, diagram and source pins.")


def receipts():
    for part in PARTS:
        report = read(f"audit/{part}-export.json")
        record = read(f"audit/{part}-kernels.json")
        assert record["export"] == report["file"] == part + ".ndjson"
        assert record["sha256"] == report["sha256"] == sha(f"exports/{part}.ndjson.gz", gzip.open)
        assert tuple(r["command"][0] for r in record["runs"]) == CHECKERS
        assert all(r["status"] == 0 for r in record["runs"])
        assert set(report["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
    negative = read("audit/negative-kernels.json")
    assert tuple(r["command"][0] for r in negative["runs"]) == CHECKERS
    assert all(r["status"] != 0 for r in negative["runs"])
    print("All five exports match recorded checks. No proof checker was run in this step.")


if __name__ == "__main__":
    manifest()
    receipts()
    census = run("finite/replay.py")
    assert census == (ROOT / "audit/census.txt").read_text()
    print(census, end="")
    assert json.loads(run("finite/minimizers.py")) == read("audit/minimizers.json")
    print("Reproduced the set of 7,315 labelled minimizers.")
    run("-m", "unittest", "discover", "-s", "finite", "-v")
    assert json.loads(run("checks/dependencies.py", "audit/dependencies.txt")) == read("audit/comparison.json")
    print("Reproduced both reachability profiles from the saved dependency walk.")
    figure.check()
    run("-m", "unittest", "discover", "-s", "checks", "-v")
