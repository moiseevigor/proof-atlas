"""Paired pilot controls. All records are synthetic."""

from itertools import product
import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas import cohort, starter, study


class CohortTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        self.project = self.base / "transfer"
        self.folder = self.base / "pilot"
        starter.init(self.project, example="transfer")
        self.plan = study.read_plan("transfer")
        cohort.assign(self.project, self.folder, self.plan, 2, study.GUIDE_MODES)
        self.register = self.folder / "allocation.json"
        self.record = json.loads(self.register.read_bytes())
        self.rows = sorted(self.record["assignments"], key=lambda r: (r["pair"], r["mode"] == "guided"))

    def collect(self, blind=None):
        return cohort.summarize(self.project, self.folder, self.plan, blind)

    def send(self, i, correct=4):
        row = self.rows[i]
        answers = [
            dict(
                citation=t["citations"][0],
                verdict=t["expected"],
                quantity=t["quantity"]["value"] if j < correct else "?",
                explanation="Private reader text",
            )
            for j, t in enumerate(self.plan["tasks"])
        ]
        path = self.folder / "responses" / f"r{i}.json"
        path.write_text(json.dumps(dict(mode=row["mode"], study=row["study"], answers=answers)))
        return path

    def review(self, i, credit):
        directory = self.base / f"sheets{i}"
        self.collect(directory)
        [path] = directory.iterdir()
        data = json.loads(path.read_text().split('id="data">')[1].split("</script>")[0])
        self.assertEqual(set(data), {"sheet", "items"})
        judgments = [
            dict(
                question=j + 1,
                reasoning=j < credit,
                assumption=True,
                scope=True,
                condition_disclosed=j == 0,
                note="Private reviewer text",
            )
            for j in range(4)
        ]
        file = self.folder / "reviews" / f"g{i}.json"
        file.write_text(json.dumps(dict(sheet=data["sheet"], judgments=judgments)))
        return file

    def test_bounds_and_disclosure(self):
        empty = self.collect()
        self.assertEqual(empty["primary"]["all_assigned_mean_bounds"], [-4, 4])
        self.assertIsNone(empty["primary"]["complete_pair_mean"])
        self.send(0)
        self.review(0, 1)
        self.send(1)
        self.review(1, 3)
        self.send(2, 2)
        result = self.collect()
        self.assertNotIn("Private", json.dumps(result))
        self.assertEqual(result["groups"]["located"]["awaiting_review"], 1)
        self.assertEqual(result["groups"]["located"]["unsure_quantity"], 2)
        self.assertEqual(result["groups"]["guided"]["missing"], 1)
        self.assertEqual(result["groups"]["guided"]["disclosed_readers"], 1)
        self.assertEqual(result["primary"]["complete_pair_mean"], 2)
        possible = [(3 - 1 + b - a) / 2 for a, b in product(range(3), range(5))]
        self.assertEqual(result["primary"]["all_assigned_mean_bounds"], [min(possible), max(possible)])
        self.review(2, 4)
        self.send(3)
        self.review(3, 0)
        final = self.collect()
        self.assertEqual(final["primary"]["differences"], {2: 1, -2: 1})
        self.assertEqual(final["primary"]["all_assigned_mean_bounds"], [0, 0])

    def test_duplicate_and_wrong_return(self):
        p = self.send(0)
        duplicate = self.folder / "responses" / "again.json"
        duplicate.write_bytes(p.read_bytes())
        with self.assertRaisesRegex(ValueError, "Duplicate return"):
            self.collect()
        record = json.loads(p.read_bytes())
        duplicate.write_text(json.dumps(dict(record, study="outside")))
        with self.assertRaisesRegex(ValueError, "outside"):
            self.collect()
        duplicate.unlink()
        p.write_text(json.dumps(dict(record, mode="guided")))
        with self.assertRaisesRegex(ValueError, "condition"):
            self.collect()

    def test_changed_review_and_missing_folder(self):
        p = self.send(0)
        self.review(0, 2)
        p.write_text(p.read_text().replace("Private reader", "Different reader"))
        with self.assertRaisesRegex(ValueError, "changed explanation"):
            self.collect()
        p.parent.rename(self.base / "lost")
        with self.assertRaisesRegex(ValueError, "Missing responses"):
            self.collect()

    def test_edited_pages_and_reversed_comparison(self):
        self.record["modes"].reverse()
        self.register.write_text(json.dumps(self.record))
        with self.assertRaisesRegex(ValueError, "Assignment"):
            self.collect()
        self.record["modes"].reverse()
        self.register.write_text(json.dumps(self.record))
        (self.folder / "pages" / "0001.html").write_text("different")
        with self.assertRaisesRegex(ValueError, "saved page changed"):
            self.collect()

    def test_no_overwrites(self):
        with self.assertRaisesRegex(ValueError, "fresh"):
            cohort.assign(self.project, self.folder, self.plan, 1, study.GUIDE_MODES)
        with self.assertRaisesRegex(ValueError, "outside"):
            self.collect(self.folder / "responses" / "hidden" / "sheets")
        self.assertFalse((self.folder / "responses" / "hidden").exists())
