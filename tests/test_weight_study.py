import csv
from fractions import Fraction
from pathlib import Path
import tempfile
import unittest

from proof_atlas import starter, study


class WeightStudyTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "data"
        starter.init(self.root, example="admissions-linked")
        self.plan = study.read_plan("weights")

    def test_matched_materials(self):
        linked, worked = [study.prepare(self.root, self.plan, mode) for mode in study.WEIGHT_MODES]
        for field in ("questions", "quantities", "context", "passages", "table", "formal"):
            self.assertEqual(linked[field], worked[field])
        self.assertNotEqual(linked["study"], worked["study"])
        self.assertNotIn("worked", linked)
        self.assertEqual(worked["worked"].count("data-weight-route="), 12)
        self.assertEqual(linked["tableLinks"]["cells"], worked["tableLinks"]["cells"][:24])
        for data in linked, worked:
            page = study.render(data)
            for task in self.plan["tasks"]:
                self.assertNotIn(task["rubric"], page)
                if "quantity" in task:
                    self.assertNotIn(task["quantity"]["value"], page)
        with self.assertRaisesRegex(ValueError, "another edition or mode"):
            study.score(self.root, self.plan, dict(mode="linked", study=worked["study"]))

    def test_missing_trace(self):
        self.plan["formal"][0]["focus"].pop()
        for mode in study.WEIGHT_MODES:
            with self.assertRaisesRegex(ValueError, "Missing weight focus"):
                study.prepare(self.root, self.plan, mode)
        with self.assertRaisesRegex(ValueError, "Unknown study mode"):
            study.prepare(self.root, study.read_plan("sensitivity"), "worked")

    def test_transfer_from_records(self):
        with (self.root / "datasets/UCBAdmissions.csv").open() as source:
            rows = list(csv.DictReader(source))

        def count(**keys):
            return sum(int(r["Freq"]) for r in rows if keys.items() <= r.items())

        def rate(dept, group):
            return Fraction(count(Dept=dept, Gender=group, Admit="Admitted"), count(Dept=dept, Gender=group))

        def half(first, second, group):
            return (rate(first, group) + rate(second, group)) / 2

        a = rate("A", "Female")
        self.assertGreater(a / 4, a * Fraction(count(Dept="A"), count()))
        be = half("B", "E", "Female")
        self.assertGreater(be, half("B", "E", "Male"))
        ce = half("C", "E", "Male")
        self.assertGreater(ce, half("C", "E", "Female"))
        for task, value in zip(self.plan["tasks"][:3], (a / 4, be, ce), strict=True):
            self.assertEqual(round(value * 10000), 100 * Fraction(task["quantity"]["value"]))
