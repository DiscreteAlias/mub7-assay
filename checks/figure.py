"""Check SVG labels and endpoints against the matrix printed by Lean."""
import json
import struct
import sys
import xml.etree.ElementTree as ET
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with Python assertions enabled")

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "finite"))
import witnesses

SVG = "{http://www.w3.org/2000/svg}"


def check(svg_path=ROOT / "assets/mub7.svg"):
    matrix = json.loads((ROOT / "audit/figure-check.txt").read_text().splitlines()[0])
    assert len(matrix) == 8
    assert witnesses.inspect(matrix) == {
        "failed": ["f"], "P_fours": [[0, 1, 2, 3], [4, 5, 6, 7]]
    }
    assert (matrix[2][4], matrix[4][5], matrix[2][5]) == ("D", "P", "U")
    root = ET.parse(svg_path).getroot()
    ids = [e.get("id") for e in root.iter() if e.get("id")]
    assert len(set(ids)) == len(ids)
    points = []
    for i in range(8):
        vertex = root.find(f".//*[@id='v{i}']")
        circle = vertex.find(SVG + "circle")
        text = vertex.find(SVG + "text")
        assert text.text == str(i)
        x, y = (float(circle.get(k)) for k in ("cx", "cy"))
        assert float(text.get("x")) == x and abs(float(text.get("y")) - y) < 30
        points.append((x, y))
    assert len(set(points)) == 8
    edges = root.find(".//*[@id='pairs']")
    assert len(edges) == 28
    for i, j in combinations(range(8), 2):
        edge = edges.find(f"./*[@id='edge-{i}-{j}']")
        label = matrix[i][j]
        assert edge is not None and edge.get("data-label") == label, (i, j, label)
        offsets = {"P": [0], "D": [-6, 6], "U": [0] if (i, j) == (2, 5) else []}
        lines = edge.findall(SVG + "line")
        assert len(lines) == len(edge) == len(offsets[label]), (i, j)
        for line, dy in zip(lines, offsets[label], strict=True):
            assert bool(line.get("stroke-dasharray")) == (label == "U")
            assert float(line.get("stroke-width")) > 0 and line.get("stroke") != "none"
            for n, v in enumerate((i, j), 1):
                x, y = points[v]
                assert (float(line.get(f"x{n}")), float(line.get(f"y{n}"))) == (x, y+dy)
    with (ROOT / "assets/mub7.png").open("rb") as f:
        assert f.read(8) == b"\x89PNG\r\n\x1a\n"
        assert f.read(8) == b"\0\0\0\rIHDR"
        assert struct.unpack(">II", f.read(8)) == (1800, 1512)
    print("Figure matches the 28 Lean labels, both P fours and the DPU triangle.")


if __name__ == "__main__":
    check()
