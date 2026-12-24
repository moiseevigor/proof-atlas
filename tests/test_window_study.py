import copy
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from proof_atlas import assessment, cohort, starter, study


class WindowStudy(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.article = self.root / "article"
        starter.init(self.article, example="touching")
        self.plan = study.read_plan("windows")

    def test_isolation(self):
        a, b = assessment.materials(self.article, self.plan, assessment.MODES, self.root, write=True).values()
        self.assertNotEqual(a.pop("study"), b.pop("study"))
        self.assertEqual(a, b)
        self.assertEqual(
            set(a), {"mode", "title", "context", "passages", "questions", "formal", "quantities", "multiple"}
        )
        self.assertTrue(a["multiple"])
        sites = []
        for mode in assessment.MODES:
            root = self.root / "reading" / mode
            files = {p.relative_to(root).as_posix(): p.read_bytes() for p in root.rglob("*") if p.is_file()}
            self.assertNotIn(b"Ridge.red", files["atlas.config.json"])
            flag = f' data-window-study="{mode}"'.encode()
            self.assertEqual(files["index.html"].count(flag), 1)
            files["index.html"] = files["index.html"].replace(flag, b"")
            sites.append(files)
        self.assertEqual(*sites)
        (root / "index.html").write_bytes(files["index.html"])
        with self.assertRaisesRegex(ValueError, "site changed"):
            assessment.materials(self.article, self.plan, assessment.MODES, self.root)

    def test_different_edition(self):
        project = self.root / "other"
        starter.init(project, example="logged")
        with self.assertRaisesRegex(ValueError, "touching"):
            assessment.materials(project, self.plan, assessment.MODES, self.root, write=True)

    def test_key_constraints(self):
        for changed in [
            dict(detector=[13, 19]),
            dict(duration=True),
            dict(start=-1),
            dict(red=[6, 6]),
            dict(blue=[13, 15]),
            dict(station="Lake"),
        ]:
            plan = copy.deepcopy(self.plan)
            plan["runs"][0].update(changed)
            with self.assertRaises(ValueError):
                assessment.plan_from_records(plan)
        plan = copy.deepcopy(self.plan)
        plan["order"][0] = plan["order"][1]
        with self.assertRaises(ValueError):
            assessment.plan_from_records(plan)

    def test_scores(self):
        data = assessment.materials(self.article, self.plan, assessment.MODES, self.root, write=True)[
            "reference"
        ]
        answers = [
            dict(
                verdict=t["expected"],
                citation=t["citations"][:],
                quantity=t["quantity"]["value"],
                explanation="Synthetic",
            )
            for t in self.plan["tasks"]
        ]
        answers[0]["citation"].append(7)
        answers[1]["citation"].pop()
        answers[2]["verdict"] = "supported"
        answers[3]["quantity"] = "2"
        report = study.score_prepared(
            data, self.plan, dict(study=data["study"], mode="assessment", answers=answers)
        )
        marks = cohort.credits(report, require_records=True)
        self.assertEqual(marks["localized"], 2)
        self.assertEqual(marks["false_acceptance"], 1)
        self.assertEqual(marks["correct_quantity"], 3)
        self.assertEqual(marks["upper"], 0)
