from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from proof_atlas import assessment, cohort, starter, study


class OverlapStudyTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.article = self.root / "panel"
        self.plan = study.read_plan("overlap")
        starter.init(self.article, example="overlap")

    def materials(self, write=True):
        return assessment.materials(self.article, self.plan, assessment.MODES, self.root, write=write)

    def test_sites(self):
        a, b = self.materials().values()
        self.assertNotEqual(a.pop("study"), b.pop("study"))
        self.assertEqual(a, b)
        self.assertFalse({"tasks", "runs", "rubric", "expected"} & a.keys())
        roots = [self.root / "reading" / mode for mode in assessment.MODES]

        def inventory(root):
            return {p.relative_to(root): p.read_bytes() for p in root.rglob("*") if p.is_file()}

        first, second = map(inventory, roots)
        self.assertEqual(
            first.pop(Path("index.html")).replace(b'"reference"', b'"walkthrough"'),
            second.pop(Path("index.html")),
        )
        self.assertEqual(first, second)
        (roots[0] / "index.html").write_bytes((roots[1] / "index.html").read_bytes())
        with self.assertRaisesRegex(ValueError, "site changed"):
            self.materials(False)

    def test_partial(self):
        data = self.materials()["reference"]
        answers = [
            dict(verdict=v, citation=c, quantity=n, explanation="Synthetic")
            for v, c, n in [
                ("supported", [0], "3"),
                ("unsupported", [1, 7], "4"),
                ("supported", [2, 4], "2"),
                ("supported", [3, 6], "1"),
            ]
        ]
        response = dict(study=data["study"], mode="assessment", answers=answers)
        report = study.score_prepared(data, self.plan, response)
        counts = cohort.credits(report, require_records=True)
        self.assertEqual(
            [counts[k] for k in ("upper", "localized", "correct_verdict", "correct_quantity")], [1, 3, 3, 3]
        )

    def test_invalid_records(self):
        for change in (dict(g=10), dict(l=-1), dict(r=True), dict(farm="Cape")):
            plan = study.read_plan("overlap")
            plan["runs"][0].update(change)
            with self.assertRaises(ValueError):
                assessment.plan_from_records(plan)
