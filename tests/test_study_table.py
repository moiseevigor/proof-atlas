import tempfile
import unittest
from pathlib import Path
from proof_atlas import starter, study


class TableStudyTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "data"
        starter.init(self.root, example="sensitivity")
        self.plan = study.read_plan("sensitivity")

    def test_isolation(self):
        cases = [study.prepare(self.root, self.plan, mode) for mode in study.TABLE_MODES]
        for data in cases:
            for field in ("passages", "questions", "quantities", "context", "table"):
                self.assertEqual(data[field], cases[0][field])
            self.assertNotIn("rubric", study.render(data))
        self.assertEqual(len({d["study"] for d in cases}), 4)
        self.assertEqual(cases[0]["formal"], [])
        self.assertNotIn("packet", cases[1]["formal"][0])
        geo, linked = cases[-2:]
        self.assertEqual(geo["formal"], linked["formal"])
        self.assertNotIn("tableLinks", geo)
        self.assertEqual(len(linked["tableLinks"]["cells"]), 9)
        for cell in linked["tableLinks"]["cells"]:
            focus = linked["formal"][0]["focus"]
            self.assertEqual(cell["route"], focus[3 * (cell["row"] - 1) + cell["col"]]["route"])

    def test_unmatched(self):
        with self.assertRaisesRegex(ValueError, "Unknown study mode"):
            study.prepare(self.root, study.read_plan("drift"), "linked")
        self.plan["formal"][0]["focus"].pop()
        with self.assertRaisesRegex(ValueError, "Missing table focus"):
            study.prepare(self.root, self.plan, "linked")
        self.plan["table_key"] = "0-3"
        with self.assertRaisesRegex(ValueError, "Unknown table anchor"):
            study.prepare(self.root, self.plan, "geometry")

    def test_bound_response(self):
        data = study.prepare(self.root, self.plan, "linked")
        answers = [
            dict(citation=t["citations"][0], verdict=t["expected"], quantity=q, explanation="Synthetic")
            for t, q in zip(self.plan["tasks"], ["67", "23", "109", "86"], strict=True)
        ]
        response = dict(mode="linked", study=data["study"], answers=answers)
        report = study.score(self.root, self.plan, response)
        self.assertTrue(
            all(r["correct"] and r["quantity"]["correct"] and r["localized"] for r in report["results"])
        )
        with self.assertRaisesRegex(ValueError, "another edition"):
            study.score(self.root, self.plan, response | dict(mode="geometry"))
