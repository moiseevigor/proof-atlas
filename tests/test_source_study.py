import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas import starter, study


class SourceStudyTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "echo"
        starter.init(self.root, example="echo")
        self.plan = study.read_plan("echo")

    def page(self, mode):
        return study.prepare(self.root, self.plan, mode)

    def test_matched_material(self):
        pages = [self.page(mode) for mode in ("article", "paths", "shared")]
        self.assertNotIn("edges", pages[0])
        self.assertEqual(pages[1]["edges"], pages[2]["edges"])
        self.assertEqual(len({p["study"] for p in pages}), 3)
        for page in pages:
            self.assertFalse(page["formal"])
            for field in ("context", "questions", "passages", "quantities"):
                self.assertEqual(page[field], pages[0][field])
            html = study.render(page)
            for task in self.plan["tasks"]:
                self.assertNotIn(task["rubric"], html)
            self.assertNotIn('"expected"', html)
        for mode in study.TREE_MODES + ("lean", "linked"):
            with self.assertRaises(ValueError):
                self.page(mode)

    def test_pins(self):
        self.plan["edges"].pop()
        with self.assertRaisesRegex(ValueError, "citation graph"):
            self.page("article")
        self.plan = study.read_plan("echo")
        self.plan["passages"][1]["quote"] = "A listener"
        with self.assertRaisesRegex(ValueError, "quotation"):
            self.page("shared")

    def test_coverage_and_blinding(self):
        page = self.page("paths")
        answers = []
        for task in self.plan["tasks"]:
            answer = dict(citation=task["citations"][::-1], explanation="Simulated", verdict=task["expected"])
            if "quantity" in task:
                answer["quantity"] = task["quantity"]["value"]
            answers.append(answer)
        response = dict(mode="paths", study=page["study"], answers=answers)
        report = study.score(self.root, self.plan, response)
        self.assertTrue(all(r["localized"] and r["correct"] for r in report["results"]))
        blinded = study.review_sheet(report)
        answers[0]["citation"] = [0, 3]
        answers[0]["verdict"] = "supported"
        changed = study.score(self.root, self.plan, response)
        self.assertEqual(study.review_sheet(changed), blinded)
        row = changed["results"][0]
        self.assertTrue(row["false_acceptance"])
        self.assertFalse(row["localized"])
        self.assertEqual(row["coverage"], {"missing": [1, 2], "extra": [3]})
        with self.assertRaisesRegex(ValueError, "another edition"):
            study.score(self.root, self.plan, response | {"mode": "shared"})
        for invalid in ([], 1, [1, 1], [True], [-1], [4], ["1"]):
            answers[0]["citation"] = invalid
            with self.assertRaisesRegex(ValueError, "passage set"):
                study.score(self.root, self.plan, response)
