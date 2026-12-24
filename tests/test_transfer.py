"""Matched evidence and private grading for the guide comparison."""

from fractions import Fraction
from pathlib import Path
import tempfile
import unittest

from proof_atlas import starter, study


class TransferStudy(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "data"
        starter.init(self.root, example="transfer")
        self.plan = study.read_plan("transfer")

    def test_matched_materials(self):
        located, guided = [study.prepare(self.root, self.plan, m) for m in study.GUIDE_MODES]
        self.assertNotEqual(located["study"], guided["study"])
        control = study.render(located)
        self.assertEqual(len(guided["notes"]), 5)
        for note, base in zip(guided["notes"], located["notes"], strict=True):
            for field in ("explanation", "question"):
                self.assertNotIn(note[field], control)
            self.assertEqual(base, {k: v for k, v in note.items() if k not in ("explanation", "question")})
        for item in (located, guided):
            page = study.render(item)
            for task in self.plan["tasks"]:
                self.assertNotIn(task["rubric"], page)
                self.assertNotIn(task["quantity"]["value"], page)
            for key in ("study", "mode", "notes"):
                item.pop(key)
        self.assertEqual(located, guided)

    def test_stale_material(self):
        self.plan["guide_sha256"] = "changed"
        with self.assertRaisesRegex(ValueError, "changed reading guide"):
            study.prepare(self.root, self.plan, "located")
        self.plan = study.read_plan("transfer")
        self.plan["formal"][0]["focus"].pop(0)
        with self.assertRaisesRegex(ValueError, "traced study occurrence"):
            study.prepare(self.root, self.plan, "guided")

    def test_extrema_and_marks(self):
        answers = []
        for t, (r, d) in zip(self.plan["tasks"], [(25, 12), (20, None), (8, 30), (40, 0)], strict=True):
            losses = [
                35 - e + f for e in range(-r, r + 1) for f in range(-r, r + 1) if d is None or abs(e - f) <= d
            ]
            self.assertEqual(Fraction(min(losses), 100), Fraction(t["quantity"]["value"]))
            answers.append(
                dict(
                    citation=t["citations"][0],
                    verdict=t["expected"],
                    explanation="Synthetic",
                    quantity=t["quantity"]["value"],
                )
            )
        data = study.prepare(self.root, self.plan, "guided")
        result = study.score(self.root, self.plan, dict(study=data["study"], mode="guided", answers=answers))
        self.assertTrue(
            all(
                r["correct"]
                and r["localized"]
                and r["quantity"]["correct"]
                and r["explanation_credit"] is None
                for r in result["results"]
            )
        )
        with self.assertRaisesRegex(ValueError, "another edition"):
            study.score(self.root, self.plan, dict(study=data["study"], mode="located", answers=answers))
