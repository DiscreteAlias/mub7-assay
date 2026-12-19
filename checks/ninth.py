"""Offline checks for the Missing Ninth. No proof checker runs here."""
import gzip
import sys
from pathlib import Path

from verify import CHECKERS, ROOT, manifest, read, run, sha


def receipts():
    roots = (ROOT / "checks/ninth-roots.txt").read_text().split()
    printed = [line.split()[-1] for line in (ROOT / "proof/Ninth.lean").read_text().splitlines()
               if line.startswith("#print axioms ")]
    assert roots == printed and len(set(roots)) == len(roots) == 28
    axioms = (ROOT / "audit/ninth-axioms.txt").read_text().splitlines()
    assert [line.split()[0] for line in axioms] == roots
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for line in axioms:
        assert set(line.split("[")[1].rstrip("]").split(", ")) <= allowed, line
    proof = read("audit/ninth-export.json")
    assert set(roots) <= set(proof["local_theorems"])
    assert set(proof["axioms"]) <= allowed
    assert proof["file"] == "ninth.ndjson" and proof["changes_to_negative_control"] == 0
    valid = read("audit/ninth-kernels.json")
    bad = read("audit/ninth-negative.json")
    assert valid["export"] == proof["file"] and bad["export"] == "invalid.ndjson"
    assert valid["sha256"] == proof["sha256"] == sha("exports/ninth.ndjson.gz", gzip.open)
    assert valid["sha256"] != bad["sha256"]
    for record in valid, bad:
        assert tuple(r["command"][0] for r in record["runs"]) == CHECKERS
    for ok, fail in zip(valid["runs"], bad["runs"], strict=True):
        assert ok["binary_sha256"] == fail["binary_sha256"]
        assert ok["status"] == 0 and fail["status"] != 0
    print("Missing Ninth. All 28 roots and both recorded replay logs match the manifest.")


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--receipts"]):
        sys.exit("Usage: python3 -B checks/ninth.py [--receipts]")
    manifest()
    receipts()
    if not sys.argv[1:]:
        for prog, report in [("four", "counts"), ("completion", "completion"),
                             ("extensions", "extensions"), ("gap", "gap")]:
            path = Path("missing-ninth")
            observed = run(str(path / (prog + ".py")))
            assert observed == (ROOT / path / (report + ".txt")).read_text(), prog
            print(f"Reproduced {prog}.py")
        assert run("checks/ninth_figure.py") == (ROOT / "missing-ninth/Four-extensions.svg").read_text()
        print("Recomputed all four boards, scores and the extension drawing.")
        print("80,640 oriented optima at each size. Extension scores 6, 10, 10, 18.")
        print("Global gap through 83,934 partition pairs. Exactly 1,451,520 labelled tens.")
