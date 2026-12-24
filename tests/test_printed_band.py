import gzip
import json
from pathlib import Path
import unittest
from tempfile import TemporaryDirectory

from proof_atlas import bounds, starter
from proof_atlas.printed_band import predicate


class PrintedBand(unittest.TestCase):
    def test_signed_and_zero(self):
        for text, width, span in (
            ("-1.5", False, "(-30) - 1 < 20 * x ∧ 20 * x < (-30) + 1"),
            ("-1.50", False, "(-300) - 1 ≤ 200 * x ∧ 200 * x ≤ (-300) + 1"),
            ("0.00", True, "0 ≤ 200 * x ∧ 200 * x ≤ 0 + 1"),
        ):
            statement, computed = predicate(text, "nearest-even", width, "x", 0)
            self.assertIn(f'"{text}"', statement)
            self.assertEqual(computed, span)

    def test_options(self):
        base = dict(weights=["1"], relation=">", threshold="0")
        for extra in [
            dict(decode=True),
            dict(decode=1, rounding="closed"),
            dict(decode=False, rounding="nearest-even"),
        ]:
            with self.assertRaises(ValueError):
                bounds.derive([dict(label="A", center="3", radius="2")], base | extra, 0, "cm")

    def test_compiled_literals(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp) / "digits"
            starter.init(root, example="digits")
            spec = json.loads((root / "bounds.json").read_bytes())
            terms = json.loads((root / "atlas.json").read_bytes())
            book = json.loads((root / "books.json").read_bytes())[0]
            self.assertEqual(len(terms), 4)
            for i, term in enumerate(terms):
                data = json.loads(gzip.decompress((root / f"terms/{i}.gz").read_bytes()))
                stack = [data["type"]]
                strings = []
                while stack:
                    node = stack.pop()
                    p = data["payloads"][node]
                    if data["kind"][node] == 9 and p["literalKind"] == "strVal":
                        strings.append(p["value"])
                    stack.extend(reversed(data["children"][node]))
                self.assertEqual(strings, ["67.4", "0.5", "73.04", "1.04"])
                self.assertEqual(term["line"], data["lean"].split("theorem ")[0].count("\n") + 1)
            spec["inputs"][0]["radius"] = "0.50"
            with self.assertRaises(ValueError):
                bounds.check_edition(root, spec, terms, book)
