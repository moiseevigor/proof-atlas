from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from proof_atlas import assessment, cohort, starter, study


class HabitatTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.article = self.root / "survey"
        self.plan = study.read_plan("habitats")
        starter.init(self.article, example="order")

    def test_sites(self):
        sites = assessment.materials(self.article, self.plan, assessment.MODES, self.root, write=True)
        a, b = [sites[k].copy() for k in assessment.MODES]
        self.assertNotEqual(a.pop("study"), b.pop("study"))
        self.assertEqual(a, b)
        self.assertFalse({"tasks", "runs", "rubric", "expected"} & a.keys())
        reference, worked = [self.root / "reading" / mode for mode in assessment.MODES]
        for path in ["original/order.md", *(f"read/0-{i}.html" for i in range(4))]:
            self.assertEqual((reference / path).read_bytes(), (worked / path).read_bytes())
        self.assertFalse((reference / "lean/Separation4.lean").exists())
        (worked / "lean/Separation4.lean").write_text("changed")
        with self.assertRaisesRegex(ValueError, "site changed"):
            assessment.materials(self.article, self.plan, assessment.MODES, self.root)

    def test_partial_answers(self):
        data = assessment.materials(self.article, self.plan, assessment.MODES, self.root, write=True)[
            "reference"
        ]
        answers = [
            dict(verdict=v, citation=c, quantity=n, explanation="Synthetic")
            for v, c, n in [
                ("supported", 0, "3"),
                ("supported", 2, "4"),
                ("unsupported", 4, "1"),
                ("supported", 6, "1"),
            ]
        ]
        response = dict(study=data["study"], mode="assessment", answers=answers)
        report = study.score_prepared(data, self.plan, response)
        counts = cohort.credits(report, require_records=True)
        self.assertEqual(
            [counts[k] for k in ("upper", "localized", "correct_verdict", "correct_quantity")], [1, 3, 3, 3]
        )

    def test_multiple_minimizers(self):
        run = self.plan["runs"][-1]
        run["counts"][1] = [8, 10, 7, 10]
        self.assertEqual(assessment.plan_from_records(self.plan)["tasks"][-1]["citations"], [6, 7])
        run["counts"][1] = [8, 10, 8, 10]
        with self.assertRaisesRegex(ValueError, "same observed verdict"):
            assessment.plan_from_records(self.plan)
