"""Ensure label, line-style and geometry mutations cannot pass the figure check."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import tempfile
import unittest
import xml.etree.ElementTree as ET

import figure


class TestFigure(unittest.TestCase):
    def test_changed_drawing(self):
        for name, xpath, attr, value in [
            ("wrong label", "edge-2-4", "data-label", "P"),
            ("wrong endpoint", "edge-0-1", "x2", "500"),
            ("solid U", "edge-2-5", "stroke-dasharray", ""),
        ]:
            with self.subTest(name=name), tempfile.TemporaryDirectory() as td:
                doc = ET.parse(figure.ROOT / "assets/mub7.svg")
                item = doc.find(f".//*[@id='{xpath}']")
                if attr != "data-label":
                    item = item.find(figure.SVG + "line")
                item.set(attr, value)
                changed = Path(td) / "test.svg"
                doc.write(changed, encoding="utf-8")
                with self.assertRaises(AssertionError), redirect_stdout(StringIO()):
                    figure.check(changed)
