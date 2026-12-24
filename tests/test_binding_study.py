"""Scope assessment controls with known lexical identities and synthetic judgments."""

from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas import cohort, starter, study


class BindingStudyTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "records"
        starter.init(self.root, example="reversals")
        self.plan = study.read_plan("scope-records")
        self.data = study.prepare(self.root, self.plan, "nested")
        space = "type/body/body/body"
        trim = space + "/body"
        c = "type/body/body/value/body"
        self.response = dict(mode="nested", study=self.data["study"], answers=[])
        for task, picks in zip(
            self.plan["tasks"],
            [[space, trim], [c, c], [space + "/value/body", trim + "/value/body"], [trim, trim]],
            strict=True,
        ):
            answer = dict(entries=picks, verdict="supported" if picks[0] == picks[1] else "unsupported")
            self.response["answers"].append(
                dict(routes=task["routes"], initial=deepcopy(answer), final=answer, explanation="Synthetic")
            )

    def score(self):
        return study.score_prepared(self.data, self.plan, self.response)

    def test_select_names_and_paths(self):
        self.plan["binding"]["privateNote"] = "Never copy this"
        flat = study.prepare(self.root, self.plan, "flat")
        self.assertEqual(self.data["pairs"], flat["pairs"])
        self.assertNotEqual(self.data["study"], flat["study"])
        for word in ["Never copy this", "rubric", '"expected"']:
            self.assertNotIn(word, study.render(flat))
        first, second, third, fourth = self.score()["results"]
        self.assertTrue(all(r["resolved"] for r in [first, second, third, fourth]))
        self.assertEqual(
            [r["verdict"] for r in (first, second, third, fourth)],
            ["unsupported", "supported", "unsupported", "supported"],
        )
        self.assertEqual(third["rubric"].count("λ cs"), 2)
        self.assertNotEqual(*third["entries"])
        sheet = json.dumps(study.review_sheet(self.score()))
        for word in ['"mode"', '"matches"', '"correct"', '"verdict"', '"initial"']:
            self.assertNotIn(word, sheet)

    def test_wrong_and_unknown(self):
        a, b, c, d = self.response["answers"]
        a["initial"]["verdict"] = "supported"
        b["final"]["entries"][0] = "?"
        c["final"]["entries"][0] = "type/body/body/body/value"
        d["final"]["verdict"] = "unsure"
        report = self.score()
        result = cohort.credits(report)
        self.assertEqual(result["bindings"]["initial_false_acceptance"], 1)
        self.assertEqual(result["bindings"]["gained"], 1)
        self.assertEqual(result["bindings"]["lost"], 3)
        self.assertEqual(result["upper"], 1)
        self.assertIsNone(result["primary"])
        self.assertIsNone(report["results"][1]["matches"][0])
        self.assertIs(report["results"][2]["matches"][0], False)
        for row in report["results"]:
            row.update(
                explanation_credit=dict(reasoning=True, assumption=True, scope=True),
                condition_disclosed=False,
            )
        self.assertEqual(cohort.credits(report)["primary"], 1)

    def test_tampering(self):
        a = self.response["answers"][0]
        for field, bad in [
            ("routes", list(reversed(a["routes"]))),
            ("initial", None),
            ("final", dict(entries=["?", "type/arg"], verdict="supported")),
            ("explanation", " "),
        ]:
            previous = a[field]
            a[field] = bad
            with self.assertRaises(ValueError):
                self.score()
            a[field] = previous
        with self.assertRaisesRegex(ValueError, "another edition"):
            study.score(self.root, self.plan, self.response | dict(mode="flat"))
        for key in ["name", "sha", "index"]:
            bad = deepcopy(self.plan)
            bad["binding"][key] = False
            with self.assertRaises(ValueError):
                study.prepare(self.root, bad, "flat")
        self.plan["tasks"][0]["expected"] = "supported"
        with self.assertRaisesRegex(ValueError, "disagrees"):
            study.prepare(self.root, self.plan, "nested")

    def test_complete_and_missing_pairs(self):
        pilot = self.root.parent / "pilot"
        cohort.assign(self.root, pilot, self.plan, 1, ["flat", "nested"])

        def report():
            return cohort.summarize(self.root, pilot, self.plan)

        self.assertEqual(report()["resolution_change"]["all_assigned_mean_bounds"], [-8, 8])
        rows = json.loads((pilot / "allocation.json").read_bytes())["assignments"]
        for row in sorted(rows, key=lambda a: a["mode"], reverse=True):
            mode = row["mode"]
            response = deepcopy(self.response)
            response.update(mode=mode, study=row["study"])
            response["answers"][0]["initial" if mode == "nested" else "final"]["entries"][0] = "?"
            (pilot / "responses" / (mode + ".json")).write_text(json.dumps(response))
            if mode == "nested":
                self.assertEqual(report()["resolution_change"]["all_assigned_mean_bounds"], [-3, 5])
        self.assertEqual(report()["resolution_change"]["complete_pair_mean"], 2)
        self.assertIsNone(report()["primary"]["complete_pair_mean"])
