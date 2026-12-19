"""Validate a fresh upstream checkout before elaborating it."""
import hashlib
import json
import sys
from pathlib import Path

BASE = Path(__file__).resolve().parents[1]
src = json.loads((BASE / "audit/sources.json").read_text())
if not __debug__:
    raise SystemExit("Use Python with assertions enabled")
checkout = Path(sys.argv[1])
mode = sys.argv[2]
assert mode in {"original", "full"}
manifest = json.loads((checkout / "lake-manifest.json").read_text())
assert {p["name"]: p["rev"] for p in manifest["packages"]} == src["dependencies"]
assert (checkout / "lean-toolchain").read_text().strip() == src["toolchain"]
expected = src["compiled_source_files"] if mode == "full" else src["original_files"]
expected = {k: v for k, v in expected.items() if k.startswith("MUB7")}
actual = {f.name: hashlib.sha256(f.read_bytes()).hexdigest()
          for f in checkout.glob("MUB7*.lean")}
assert actual == expected, sorted(actual.items() ^ expected.items())
print(f"Verified {len(actual)} {mode} upstream source files and all dependency revisions.")
