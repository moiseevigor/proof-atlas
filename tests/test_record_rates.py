from pathlib import Path
import tempfile
import json
import unittest

from proof_atlas import starter
from proof_atlas.data_review import compare_data
from proof_atlas.strata import derive


class RecordRatesTest(unittest.TestCase):
    def setUp(self):
        base = Path(__file__).resolve().parents[1] / "examples/admissions"
        self.plan = json.loads((base / "linked.json").read_bytes())
        self.raw = (base / "UCBAdmissions.csv").read_bytes()
        self.table, self.rates = self.plan["statements"][1:3]

    def test_cells(self):
        raw = self.raw.splitlines()
        flipped = b"\n".join([raw[0], *reversed(raw[1:])])
        data = {"UCBAdmissions.csv": flipped}
        for standardize in [False, True]:
            fields, source = derive(
                dict(self.rates, standardize=standardize, explain_weights=standardize),
                {"counts": self.table},
                2,
                datasets=data,
            )
            self.assertIn("[(24, 23), (22, 21)", source)
            self.assertEqual("let weighted" in source, standardize)
            cells = [item["cell"] for item in fields["alignment"] if "cell" in item]
            self.assertEqual(cells, [[r, c] for r in range(1, 9 if standardize else 8) for c in (1, 2, 3)])
            self.assertIn("pool 0 = (1198, 2691)", source)
            self.assertIn("used.eraseDups.length", source)

    def test_shares(self):
        def generate(**options):
            return derive(
                dict(self.rates, **options),
                {"counts": self.table},
                2,
                datasets={"UCBAdmissions.csv": self.raw},
            )

        fields, source = generate()
        steps = [e["weight_step"] for e in fields["alignment"] if "weight_step" in e]
        self.assertEqual(len(steps), 12)
        self.assertEqual(steps[:2], [[0, 0, 3066, 2061, 1903, 1279], [0, 1, 589, 2061, 485, 1699]])
        self.assertIn("step 0 1 589 2061 485 1699 = true", source)
        self.assertNotIn("let step", generate(explain_weights=False)[1])
        for bad in [dict(standardize=False), dict(from_records=False), dict(explain_weights=1)]:
            with self.assertRaisesRegex(ValueError, "explain_weights"):
                generate(**bad)

    def test_review(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "data"
            starter.init(root, example="admissions-linked")
            path = root / "datasets/UCBAdmissions.csv"
            before = compare_data(root, path)
            self.assertFalse(before["comparisons"][0]["source_changed"])
            rows = self.raw.splitlines()
            candidate = Path(tmp) / "new.csv"
            candidate.write_bytes(b"\n".join([rows[0], *reversed(rows[1:])]))
            moved = compare_data(root, candidate)
            self.assertTrue(moved["comparisons"][0]["source_changed"])
            self.assertFalse(moved["comparisons"][0]["exact_rates_changed"])
            self.assertEqual(moved["status"], "same-counts")

    def test_require_table(self):
        with self.assertRaisesRegex(ValueError, "frequency table"):
            derive(self.rates, {"counts": {"excerpt": self.table["excerpt"]}}, 2, datasets={})
