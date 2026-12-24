import copy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from proof_atlas import assessment, cohort, starter, study


class RoundingStudy(unittest.TestCase):
    def setUp(self):
        self.plan = study.read_plan("rounding")

    def test_exact_key(self):
        tasks = self.plan["tasks"]
        self.assertEqual([t["quantity"]["value"] for t in tasks], ["2.5", "-3.2", "1.23", "6.12"])
        self.assertEqual(
            [t["expected"] for t in tasks], ["supported", "unsupported", "unsupported", "supported"]
        )
        self.assertEqual([t["citations"] for t in tasks], [[2, 7], [1, 4], [3, 6], [0, 5]])
        variant = copy.deepcopy(self.plan)
        variant["runs"][1]["value"] = "-3.250000000000000001"
        changed = assessment.plan_from_records(variant)["tasks"][1]
        self.assertEqual(changed["quantity"]["value"], "-3.3")
        self.assertEqual(changed["expected"], "supported")

    def test_invalid_inputs(self):
        for changes in [
            dict(name="Elm"),
            dict(places=True),
            dict(rule="up"),
            dict(value="2.4"),
            dict(proposal="2.40"),
            dict(proposal="2.6"),
        ]:
            variant = copy.deepcopy(self.plan)
            variant["runs"][0].update(changes)
            with self.assertRaises(ValueError):
                assessment.plan_from_records(variant)

    def test_allocation(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            paper, pilot = root / "paper", root / "pilot"
            starter.init(paper, example="nearest")
            modes = ["reference", "walkthrough"]
            cohort.assign(paper, pilot, self.plan, 1, modes)
            reg = json.loads((pilot / "allocation.json").read_bytes())
            pages = []
            for row in reg["assignments"]:
                raw = (pilot / "pages" / row["page"]).read_text()
                pages.append(raw.replace(row["study"], "STUDY"))
                self.assertNotIn("rubric", raw)
                self.assertNotIn("walkthrough", raw)
                self.assertNotIn("reportingRule", raw)
            self.assertEqual(*pages)
            self.assertEqual(
                cohort.summarize(paper, pilot, self.plan)["primary"]["all_assigned_mean_bounds"], [-4, 4]
            )
            a, b = [pilot / "reading" / m / "index.html" for m in modes]
            self.assertEqual(
                a.read_text().replace('data-rounding-study="reference"', 'data-rounding-study="walkthrough"'),
                b.read_text(),
            )
            a.write_bytes(b.read_bytes())
            with self.assertRaisesRegex(ValueError, "Assigned reading site changed"):
                cohort.summarize(paper, pilot, self.plan)

    def test_other_edition(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            starter.init(root / "paper", example="digits")
            with self.assertRaisesRegex(ValueError, "bundled nearest"):
                cohort.assign(root / "paper", root / "pilot", self.plan, 1, ["reference", "walkthrough"])
            self.assertFalse((root / "pilot").exists())
