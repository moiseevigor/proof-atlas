from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from proof_atlas import starter, study


class ReplayStudyTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "probe"
        starter.init(self.root, example="replay")
        self.plan = study.read_plan("replay")

    def test_isolation(self):
        labels, scope = [study.prepare(self.root, self.plan, mode) for mode in study.REPLAY_MODES]
        self.assertNotEqual(labels["study"], scope["study"])
        for key in ["formal", "context", "questions", "title"]:
            self.assertEqual(labels[key], scope[key])
        self.assertEqual(labels["passages"][:-2], scope["passages"][:-2])
        for i, report in enumerate(self.plan["reports"], start=5):
            item = labels["passages"][i]
            self.assertEqual(scope["passages"][i], item | {"quote": item["quote"] + " " + report["scope"]})
            self.assertNotIn(report["scope"], study.render(labels))
        for page in [study.render(labels), study.render(scope)]:
            for task in self.plan["tasks"]:
                self.assertNotIn(task["rubric"], page)
            self.assertNotIn("fresh_object", page)

    def test_score(self):
        sheets = []
        for mode in study.REPLAY_MODES:
            data = study.prepare(self.root, self.plan, mode)
            answers = [
                dict(verdict=v, citation=c, explanation="Synthetic")
                for v, c in zip(["unsupported", "supported", "supported", "unsure"], [5, 6, 3, 1])
            ]
            response = dict(mode=mode, answers=answers, study=data["study"])
            report = study.score(self.root, self.plan, response)
            self.assertEqual([x["correct"] for x in report["results"]], [True, True, False, False])
            self.assertEqual([x["localized"] for x in report["results"]], [True, True, True, False])
            self.assertEqual([x["false_acceptance"] for x in report["results"]], [False, None, True, None])
            sheets.append(study.review_sheet(report))
            with self.assertRaisesRegex(ValueError, "another edition"):
                study.score(
                    self.root, self.plan, response | {"mode": "labels" if mode == "scope" else "scope"}
                )
        self.assertEqual(*sheets)

    def test_wrong_report(self):
        obj, source = self.plan["reports"]
        for pair in [[source, obj], [obj, obj], [obj], [obj, source | {"manifest_sha256": "0" * 64}]]:
            with self.assertRaises(ValueError):
                study.prepare(self.root, self.plan | {"reports": pair}, "labels")
        with self.assertRaisesRegex(ValueError, "mode"):
            study.prepare(self.root, self.plan, "geometry")
