from pathlib import Path
import tempfile
import json
from unittest import TestCase
from fractions import Fraction
from proof_atlas import cohort, starter, study, gauges


class GaugeTest(TestCase):
    def setUp(self):
        self.plan = study.read_plan("gauges")

    def test_exact_key(self):
        tasks = self.plan["tasks"]
        self.assertEqual(
            [x["expected"] for x in tasks], ["supported", "unsupported", "unsupported", "supported"]
        )
        self.assertEqual([x["citations"] for x in tasks], [[5], [2, 4], [1], [0, 6]])
        # Independent grid in hundredths, including each attaining pair.
        for task, run in zip(tasks, self.plan["runs"], strict=True):
            a, b = run["gauges"]

            def possible(e, f):
                for record in self.plan["records"]:
                    names = record["gauges"]
                    if not set(names) <= set([a, b]):
                        continue
                    v = e if names == [a] else f if names == [b] else e - f
                    if abs(v) > 100 * Fraction(record["limit"]):
                        return False
                return True

            limit = max(abs(e - f) for e in range(-12, 13) for f in range(-12, 13) if possible(e, f))
            self.assertEqual(Fraction(limit, 100), Fraction(task["quantity"]["value"]))

    def test_invalid_key(self):
        for run in [
            dict(gauges=["C", "A"], proposed="0"),
            dict(gauges=["Z", "A"], proposed="0"),
            dict(gauges=["A", "B"], proposed="-1"),
        ]:
            with self.assertRaises(ValueError):
                gauges.prepare(dict(self.plan, runs=self.plan["runs"] + [run]))
        with self.assertRaises(ValueError):
            gauges.prepare(
                dict(self.plan, records=self.plan["records"] + [dict(gauges=["D", "B"], limit="0.05")])
            )

    def test_paired_assessment(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "source"
            starter.init(root, example="weighing-applied")
            folder = Path(tmp) / "pilot"
            cohort.assign(root, folder, self.plan, 1, ["reference", "walkthrough"])
            register = json.loads((folder / "allocation.json").read_bytes())
            pages = []
            for row in register["assignments"]:
                text = (folder / "pages" / row["page"]).read_text()
                pages.append(text.replace(row["study"], "ID"))
                for hidden in ["rubric", "dryingLoss", "walkthrough", "0.15", "guide_sha256"]:
                    self.assertNotIn(hidden, text)
            self.assertEqual(*pages)
            a, b = [folder / "reading" / mode for mode in ("reference", "walkthrough")]
            self.assertEqual(
                [
                    p.relative_to(a)
                    for p in a.rglob("*")
                    if p.is_file() and p.read_bytes() != (b / p.relative_to(a)).read_bytes()
                ],
                [Path("atlas.config.json")],
            )
            configs = [json.loads((d / "atlas.config.json").read_bytes()) for d in (a, b)]
            for i, c in enumerate(configs):
                ev = c["replayEvidence"]
                self.assertEqual(len(json.loads(ev.pop("guide"))["applications"]), i)
                del ev["guide_sha256"]
            self.assertEqual(*configs)
            # Omit an essential record and overcite a nonbinding one.
            for row in register["assignments"]:
                answers = [
                    dict(
                        verdict=t["expected"],
                        quantity=t["quantity"]["value"],
                        citation=t["citations"],
                        explanation="Synthetic",
                    )
                    for t in self.plan["tasks"]
                ]
                if row["mode"] == "reference":
                    answers[1]["citation"] = [4]
                    answers[3]["citation"] = [0, 3, 6]
                record = dict(study=row["study"], mode="assessment", answers=answers)
                (folder / "responses" / (row["mode"] + ".json")).write_text(json.dumps(record))
            report = cohort.summarize(root, folder, self.plan)
            self.assertEqual(report["primary"]["all_assigned_mean_bounds"], [-2, 4])
            self.assertEqual(report["groups"]["reference"]["localized"], 2)
            self.assertEqual(report["groups"]["reference"]["correct_verdict"], 4)
