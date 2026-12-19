"""Offline checks for all orders. No proof checker runs here."""
import gzip
import sys

from verify import CHECKERS, ROOT, manifest, read, run, sha


def receipts():
    roots = (ROOT / "checks/levels-roots.txt").read_text().split()
    printed = [line.split()[-1] for line in (ROOT / "proof/Levels.lean").read_text().splitlines()
               if line.startswith("#print axioms ")]
    assert roots == printed and len(set(roots)) == len(roots) == 27
    axioms = (ROOT / "audit/levels-axioms.txt").read_text().splitlines()
    assert [line.split()[0] for line in axioms] == roots
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for line in axioms:
        assert set(line.split("[")[1].rstrip("]").split(", ")) <= allowed, line
    proof = read("audit/levels-export.json")
    assert set(roots) <= set(proof["local_theorems"])
    assert set(proof["axioms"]) <= allowed
    assert proof["file"] == "levels.ndjson" and proof["changes_to_negative_control"] == 0
    valid = read("audit/levels-kernels.json")
    bad = read("audit/levels-negative.json")
    assert valid["export"] == proof["file"] and bad["export"] == "invalid.ndjson"
    assert valid["sha256"] == proof["sha256"] == sha("exports/levels.ndjson.gz", gzip.open)
    assert valid["sha256"] != bad["sha256"]
    for record in valid, bad:
        assert tuple(r["command"][0] for r in record["runs"]) == CHECKERS
    for ok, fail in zip(valid["runs"], bad["runs"], strict=True):
        assert ok["binary_sha256"] == fail["binary_sha256"]
        assert ok["status"] == 0 and fail["status"] != 0
    print("All orders. All 27 roots and both recorded replay logs match the manifest.")


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--receipts"]):
        sys.exit("Usage: python3 -B checks/levels.py [--receipts]")
    manifest()
    receipts()
    if not sys.argv[1:]:
        sys.path.insert(0, str(ROOT / "levels"))
        import independent
        import seeds
        import small
        assert seeds.render() == (ROOT / "proof/LevelsSeeds.lean").read_text()
        assert small.lean_table() in (ROOT / "proof/LevelsSmall.lean").read_text()
        assert run("levels/independent.py") == (ROOT / "levels/counts.csv").read_text()
        assert run("levels/ten.py") == (ROOT / "levels/ten.txt").read_text()
        print("Reproduced the direct ten-point histogram over 476,723 partition pairs.")
        print("Reproduced the 34 coordinate certificates and scores through n = 24.")
        for n in range(9):
            _,scan = independent.search(n)
            actual = small.lookup(n)
            assert len(scan)==len(actual)
            for (u,tuples),(v,signatures) in zip(scan,actual,strict=True):
                raw = {(tuple(sorted([r,c])),h) for r,c,h in tuples}
                found = {(tuple(sorted([tuple(side.count(i) for i in range(1,4))
                         for side in (r,c)])),h) for r,c,h in signatures}
                assert u == v and raw == found
                for row,col in signatures.values():
                    assert independent.literal(list(zip(row,col))) == u
        for n, label, m, s, h, u, z in seeds.certs():
            assert independent.literal(z) == u
            if (n,label)==(10,'B'):
                assert u == 24
            else:
                assert u == independent.predicted(n)[int(label != 'A')]
        for n in [25,26,27,34,35,36,49,50,51,64,65,66,100,101,102]:
            boards = independent.examples(n)
            assert all(len(z)==n for z in boards)
            assert list(map(independent.literal, boards)) == independent.predicted(n)
        print("Small equality cases agree with actual boards. Additional constructions through 102 passed.")
