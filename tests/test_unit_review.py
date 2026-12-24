from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas import starter
from proof_atlas.unit_review import compare_units, snapshot, differences, page


class RegisterReviewTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.original = self.root / "original"
        starter.init(self.original, example="units")
        self.before = snapshot(self.original, "counts")
        self.after = deepcopy(self.before)

    def test_swapped_assignments(self):
        rows = self.after["records"]
        rows[12]["values"][1], rows[16]["values"][1] = 32, 31
        report = differences(self.before, self.after)
        self.assertTrue(report["counts_equal"])
        self.assertEqual([x["report"] for x in report["records"]], [12, 16])
        self.assertEqual(
            [(x["left"], x["right"]) for x in report["pairs"]], [(11, 12), (11, 16), (12, 14), (14, 16)]
        )
        self.assertEqual(report["pairs"][0]["before"]["shared"], ["Learner", "Class"])
        self.assertEqual(report["pairs"][0]["after"]["shared"], ["Class"])
        self.before["pairs"] = {}
        self.before["info"]["pair_index"] = False
        legacy = differences(self.before, self.after)
        self.assertIsNone(legacy["pairs"][0]["before"]["route"])
        self.assertIn("Learner, Class (computed)", page(legacy))

    def test_identifier_rename_and_moves(self):
        for row in self.after["records"].values():
            row["values"][1] += 10
            row["line"] += 1
        report = differences(self.before, self.after)
        self.assertEqual(len(report["records"]), 6)
        self.assertEqual(len(report["moved"]), 6)
        self.assertEqual(report["pairs"], [])

    def test_unmatched_and_changed_counts(self):
        rows = self.after["records"]
        rows[20] = rows.pop(16)
        rows[20]["values"][2] = 10
        self.after["counts"][3] = ["Class", 3, 4]
        report = differences(self.before, self.after)
        self.assertEqual(report["common_reports"], 5)
        self.assertFalse(report["counts_equal"])
        self.assertEqual([r["status"] for r in report["records"]], ["removed", "added"])
        self.assertEqual(report["pairs"], [])
        self.assertEqual(report["counts"][-1]["after"]["value"], 4)

    def test_edition_contract(self):
        self.after["headers"].reverse()
        with self.assertRaisesRegex(ValueError, "ordered"):
            differences(self.before, self.after)
        with self.assertRaisesRegex(ValueError, "claim"):
            compare_units(self.original, self.original, "other")
        with self.assertRaisesRegex(ValueError, "outside"):
            compare_units(self.original, self.original, site=self.original / "out")
        site = self.root / "site"
        report = compare_units(self.original, self.original, site=site)
        self.assertEqual(json.loads((site / "comparison.json").read_bytes()), report)
        self.assertEqual(report["records"], [])
        self.assertTrue((site / "after/index.html").is_file())
        with self.assertRaisesRegex(ValueError, "new comparison"):
            compare_units(self.original, self.original, site=site)
        (self.original / "read/0-2.html").write_text("wrong")
        with self.assertRaises(ValueError):
            compare_units(self.original, self.original)
