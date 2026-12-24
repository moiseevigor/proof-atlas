from fractions import Fraction
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from proof_atlas import bounds, precision, starter


class PrecisionTests(unittest.TestCase):
    def test_digits(self):
        for text, lo, hi, closed in [
            ("-1.5", "-1.55", "-1.45", False),
            ("-1.50", "-1.505", "-1.495", True),
            ("0", "-0.5", "0.5", True),
            ("2.000", "1.9995", "2.0005", True),
        ]:
            self.assertEqual(precision.band(text, "nearest-even"), (Fraction(lo), Fraction(hi), closed))
        self.assertEqual(precision.band("0.0", "nearest-even", width=True), (0, Fraction(1, 20), True))

    def case(self, center="2", radius="0.5", **options):
        inputs = [dict(label="A", center=center, radius=radius)]
        test = dict(weights=["1"], relation="<", threshold="3.05", rounding="nearest-even")
        return bounds.derive(inputs, test | options, 0, "mm")

    def test_open_limit(self):
        self.assertEqual(self.case()[0]["kind"], "bound")
        self.assertEqual(self.case(rounding="closed")[0]["kind"], "counterexample")
        self.assertEqual(self.case(threshold="3.049999999999")[0]["kind"], "counterexample")
        _, source, _ = self.case(approach=True)
        self.assertIn("x0 = (61/20 + (-1/20) * q)", source)
        self.assertIn("0 < q ∧ q ≤ 1", source)

    def test_zero_weight_and_factor(self):
        self.assertEqual(self.case(factor="0", threshold="2.5")[0]["kind"], "counterexample")
        self.assertEqual(self.case(center="1", factor="0", threshold="1.5")[0]["kind"], "bound")
        inputs = [dict(label="A", center="1", radius="0.5"), dict(label="B", center="2", radius="0")]
        test = dict(weights=["0", "-0.5"], relation=">", threshold="-1.5", rounding="nearest-even")
        self.assertEqual(bounds.derive(inputs, test, 0, "mm")[0]["kind"], "counterexample")

    def test_irrelevant_hypotheses(self):
        _, source, _ = self.case(factor="0", threshold="2.51")
        self.assertIn("(_h1 :", source)
        self.assertIn("(h2 :", source)

    def test_reject(self):
        for opts in [
            dict(radius="-0.1"),
            dict(rounding=True),
            dict(rounding="unknown"),
            dict(approach=1),
            dict(approach=True, relation="<="),
            dict(approach=True, threshold="3.1"),
            dict(approach=True, rounding="closed"),
        ]:
            with self.assertRaises(ValueError):
                self.case(**opts)

    def test_packaged(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp) / "data"
            starter.init(root, example="precision")
            terms = json.loads((root / "atlas.json").read_bytes())
            spec = json.loads((root / "bounds.json").read_bytes())
            book = json.loads((root / "books.json").read_bytes())[0]
            self.assertEqual(
                [t["name"] for t in terms],
                ["guaranteed0", "counterexample1", "guaranteed2", "counterexample3", "approach4"],
            )
            self.assertIn("3.99625", (root / "read/0-5.html").read_text())
            self.assertIn("399/100 + 1/20 * q", (root / "lean/Interval4.lean").read_text())
            spec["inputs"][0]["radius"] = "0.50"
            with self.assertRaises(ValueError):
                bounds.check_edition(root, spec, terms, book)
