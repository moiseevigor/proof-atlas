"""Synthetic reader and examiner controls for compiled step citations."""

import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas import cohort, starter, study


class StepTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "article"
        starter.init(self.root, example="reversals")
        self.plan = study.read_plan("reversals")
        self.data = study.prepare(self.root, self.plan, "geometry")
        self.steps = [dict(sha=t["sha"], route=f["route"]) for t in self.data["formal"] for f in t["focus"]]
        self.answers = []
        for i, picks in enumerate([[2], [6], [6, 5], [7], [], []]):
            self.answers.append(
                dict(
                    citation=[0, 3, 1, 3, 0, 4][i],
                    verdict="supported" if i in (0, 2, 3) else "unsupported",
                    steps=[self.steps[k - 1] for k in picks],
                    explanation="Synthetic explanation",
                )
            )
        self.answers[0]["quantity"] = "260"
        self.answers[4]["quantity"] = "16"

    def report(self):
        return study.score_prepared(
            self.data, self.plan, dict(mode="geometry", study=self.data["study"], answers=self.answers)
        )

    def test_isolation(self):
        other = study.prepare(self.root, self.plan, "linked")
        for key in ["formal", "table", "questions", "passages", "quantities"]:
            self.assertEqual(self.data[key], other[key])
        self.assertNotIn("tableLinks", self.data)
        self.assertEqual(len(other["tableLinks"]["cells"]), 6)
        for data in [other, self.data]:
            page = study.render(data)
            self.assertNotIn("common_example", page)
            self.assertNotIn("rubric", page)
        with self.assertRaisesRegex(ValueError, "Unknown study mode"):
            study.prepare(self.root, self.plan, "article")
        with self.assertRaisesRegex(ValueError, "another edition"):
            study.score_prepared(other, self.plan, dict(study=self.data["study"], mode="linked"))
        report = self.report()
        self.assertEqual(cohort.credits(report)["upper"], 6)
        self.assertIsNone(cohort.credits(report)["primary"])
        sheet = json.dumps(study.review_sheet(report))
        for hidden in ["common_bound", "geometry", self.steps[0]["route"], "localized"]:
            self.assertNotIn(hidden, sheet)

    def test_missing_extra_unsure(self):
        self.answers[2]["steps"].pop(0)
        self.answers[4]["steps"] = [self.steps[6]]
        self.answers[5]["steps"] = "?"
        self.answers[0]["citation"] = 4
        report = self.report()
        rows = report["results"]
        self.assertTrue(all(r["correct"] for r in rows))
        self.assertEqual(rows[2]["steps"]["missing"], ["common_bound"])
        self.assertEqual(rows[4]["steps"]["extra"], ["records"])
        self.assertIsNone(rows[5]["steps"]["correct"])
        self.assertEqual(cohort.credits(report)["upper"], 2)
        for r in rows:
            r.update(
                explanation_credit=dict(reasoning=True, assumption=True, scope=True),
                condition_disclosed=False,
            )
        self.assertEqual(cohort.credits(report)["primary"], 2)

    def test_bad_positions(self):
        item = self.steps[1]
        for bad in [
            None,
            [item, item],
            [item | dict(sha="0" * 64)],
            [item | dict(route="type")],
            [{"route": item["route"]}],
            ["pool_example"],
        ]:
            self.answers[0]["steps"] = bad
            with self.assertRaises(ValueError):
                self.report()
        term = self.plan["formal"][0]
        term["require_trace"] = False
        with self.assertRaisesRegex(ValueError, "traced"):
            study.prepare(self.root, self.plan, "linked")
        term["require_trace"] = True
        self.plan["tasks"][0]["steps"] = ["unknown"]
        with self.assertRaisesRegex(ValueError, "known steps"):
            study.prepare(self.root, self.plan, "linked")

    def test_paired_diagnostics(self):
        folder = self.root.parent / "pilot"
        cohort.assign(self.root, folder, self.plan, 1, ["geometry", "linked"])
        assignments = json.loads((folder / "allocation.json").read_bytes())["assignments"]
        row = next(a for a in assignments if a["mode"] == "linked")
        self.answers[2]["steps"].pop(0)
        self.answers[5]["steps"] = "?"
        response = dict(mode=row["mode"], study=row["study"], answers=self.answers)
        (folder / "responses/a.json").write_text(json.dumps(response))
        report = cohort.summarize(self.root, folder, self.plan)
        self.assertEqual(report["groups"]["geometry"]["missing"], 1)
        group = report["groups"]["linked"]
        self.assertEqual((group["correct_steps"], group["unsure_steps"]), (4, 1))
        self.assertEqual(group["step_questions"][2]["missing"], dict(common_bound=1))
        self.assertEqual(group["step_questions"][2]["correct_verdict_wrong_steps"], 1)
        self.assertEqual(group["step_questions"][5]["correct_verdict_wrong_steps"], 0)
        self.assertEqual(report["primary"]["complete_pairs"], 0)
