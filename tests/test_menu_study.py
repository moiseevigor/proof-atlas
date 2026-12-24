from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from proof_atlas import assessment, cohort, starter, study, menu_study


class MenuTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.project = self.root / "tags"
        starter.init(self.project, example="tags")
        self.plan = study.read_plan("menu")

    def test_isolation(self):
        pages = assessment.materials(self.project, self.plan, assessment.MODES, self.root, write=True)
        a, b = pages.values()
        self.assertNotEqual(a.pop("study"), b.pop("study"))
        self.assertEqual(a, b)
        self.assertFalse({"tasks", "runs", "rubric", "expected"} & a.keys())
        roots = [self.root / "reading" / mode for mode in assessment.MODES]

        def inventory(root):
            return {p.relative_to(root): p.read_bytes() for p in root.rglob("*") if p.is_file()}

        first, second = map(inventory, roots)

        def unpack(site, worked):
            config = json.loads(site.pop(Path("atlas.config.json")))
            evidence = config["replayEvidence"]
            guide = json.loads(evidence.pop("guide"))
            evidence.pop("guide_sha256")
            grid = guide["grid"]
            for key in ["source", "sha256", "digest"]:
                grid.pop(key)
            if worked:
                self.assertEqual(len(grid.pop("probes")), 3)
                grid["plan"].pop("probes")
            self.assertEqual(len(grid["results"]), 49)
            return config, guide

        self.assertEqual(unpack(first, False), unpack(second, True))
        self.assertEqual(first, second)
        (roots[0] / "atlas.config.json").write_bytes((roots[1] / "atlas.config.json").read_bytes())
        with self.assertRaisesRegex(ValueError, "site changed"):
            assessment.materials(self.project, self.plan, assessment.MODES, self.root)

    def test_bounds(self):
        for a, b, m in product(range(9), range(9), range(20)):
            pairs = [(x, y) for x in range(a + 1) for y in range(b + 1) if 2 * x + y <= m]
            witness = menu_study.maximum(a, b, m)
            self.assertIn(witness, pairs)
            self.assertEqual(sum(witness), max(map(sum, pairs)))

    def test_bad_records(self):
        for change in (dict(a=True), dict(minutes=-1), dict(above=1), dict(lab="Elm")):
            plan = study.read_plan("menu")
            plan["runs"][0].update(change)
            with self.assertRaises(ValueError):
                assessment.plan_from_records(plan)

    def test_need_both_records(self):
        data = assessment.materials(self.project, self.plan, assessment.MODES, self.root, write=True)[
            "reference"
        ]
        answers = [
            dict(
                verdict=t["expected"],
                citation=t["citations"][:1],
                quantity=t["quantity"]["value"],
                explanation="Synthetic",
            )
            for t in self.plan["tasks"]
        ]
        report = study.score_prepared(
            data, self.plan, dict(study=data["study"], mode="assessment", answers=answers)
        )
        self.assertEqual(cohort.credits(report, require_records=True)["upper"], 0)
