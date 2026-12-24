import csv
from fractions import Fraction
import html
import json
from pathlib import Path
import re
import tempfile
import unittest

from proof_atlas import starter, project
from proof_atlas.subsets import selections
from proof_atlas.subset_coverage import summary


class SubsetTest(unittest.TestCase):
    def test_archives(self):
        with tempfile.TemporaryDirectory() as tmp:
            for variant in ["records", "subsets", "coverage"]:
                root = Path(tmp) / variant
                starter.init(root, example="admissions-" + variant)
                formal = variant != "records"
                self.assertEqual(len(json.loads((root / "atlas.json").read_bytes())), int(formal))
                fragment = (root / "read/0-2.html").read_text()
                data = json.loads(html.unescape(re.search(r'data-subsets="([^"]+)"', fragment)[1]))
                with (root / "datasets/UCBAdmissions.csv").open() as f:
                    raw = list(csv.DictReader(f))
                self.assertEqual(len(data["results"]), 63)
                self.assertEqual(len({x.get("route") for x in data["results"]}), 63 if formal else 1)
                if variant == "coverage":
                    coverage = data["coverage"]
                    self.assertEqual(len(set(coverage.pop("proof").values())), 8)
                    self.assertEqual(
                        coverage, dict(opposite=47, unchanged=6, swaps=5, minimum=2, witnesses=[60])
                    )
                else:
                    self.assertNotIn("coverage", data)
                for mask, row in enumerate(data["results"], 1):
                    chosen = {d for i, d in enumerate("ABCDEF") if (mask >> i) & 1}
                    self.assertEqual({data["labels"][i] for i in row["indices"]}, chosen)

                    def total(d=None, g=None, yes=False):
                        return sum(
                            int(line["Freq"])
                            for line in raw
                            if line["Dept"] in chosen
                            and (not d or line["Dept"] == d)
                            and (not g or line["Gender"] == g)
                            and (not yes or line["Admit"] == "Admitted")
                        )

                    groups = ["Male", "Female"]
                    counts = [total(g=g, yes=yes) for g in groups for yes in [True, False]]
                    self.assertEqual(list(map(int, row["totals"])), counts)
                    rates = [Fraction(total(g=g, yes=True), total(g=g)) for g in groups]
                    rates.extend(
                        sum(
                            Fraction(total(d), total()) * Fraction(total(d, g, True), total(d, g))
                            for d in chosen
                        )
                        for g in groups
                    )
                    self.assertEqual(row["rates"], [round(x * 10000) for x in rates])
                    self.assertEqual(
                        row["signs"],
                        ["<" if a < b else ">" if a > b else "=" for a, b in (rates[:2], rates[2:])],
                    )
                (root / "datasets/UCBAdmissions.csv").write_bytes(b"edited")
                with self.assertRaises(ValueError):
                    project.validate(root)

    def test_rounding_and_ties(self):
        rows = [("X", [1, 20000, 0, 1]), ("Y", [1, 3, 2, 6])]
        result = selections(rows)
        self.assertEqual(result[0]["rates"], [0, 0, 0, 0])
        self.assertEqual(result[0]["signs"], [">", ">"])
        self.assertEqual(result[1]["signs"], ["=", "="])
        self.assertIsNone(summary(result)["minimum"])
        self.assertEqual(summary(result)["witnesses"], [])
        with self.assertRaises(ValueError):
            selections(rows * 4)
