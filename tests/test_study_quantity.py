import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from proof_atlas import starter, study


class QuantityStudyTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "drift"
        starter.init(self.root, example="drift")
        self.plan = study.read_plan("drift")

    def test_isolation_and_routes(self):
        for mode in study.MODES:
            data = study.prepare(self.root, self.plan, mode)
            page = study.render(data)
            self.assertNotIn("0.15", page)
            self.assertNotIn("rubric", page)
            self.assertNotIn("stabilityAnswers", page)
            self.assertEqual(len(data["quantities"]), 4)
            if mode == "geometry":
                focus = data["formal"][0]["focus"]
                self.assertEqual(len(focus), 11)
                self.assertEqual(sum(any(f["kind"] == "not" for f in t["frames"]) for t in focus), 2)

    def test_exact_and_independent(self):
        data = study.prepare(self.root, self.plan, "article")
        answers = [
            dict(
                citation=task["citations"][0],
                verdict=task["expected"],
                explanation="Synthetic",
                quantity=text,
            )
            for task, text in zip(
                self.plan["tasks"], ["0,60", "20.8", "0.15000000000000001", "?"], strict=True
            )
        ]
        response = dict(study=data["study"], mode="article", answers=answers)
        report = study.score(self.root, self.plan, response)
        self.assertTrue(
            all(
                r["correct"] and r["localized"] and r["explanation_credit"] is None for r in report["results"]
            )
        )
        self.assertEqual([r["quantity"]["correct"] for r in report["results"]], [True, True, False, None])
        sheet = study.review_sheet(report)
        self.assertNotIn('"correct"', json.dumps(sheet))
        self.assertIn("0,60", sheet["items"][0]["explanation"])
        answers[2]["quantity"] = "0.15"
        revised = study.score(self.root, self.plan, response)
        self.assertTrue(revised["results"][2]["quantity"]["correct"])
        with self.assertRaisesRegex(ValueError, "different explanations"):
            study.apply_review(revised, sheet)
        for bad in [None, True, 0.6, "1e-1", "", "1" * 65, "0.3 °C", "0,3.0"]:
            answers[0]["quantity"] = bad
            with self.assertRaises(ValueError):
                study.score(self.root, self.plan, response)
