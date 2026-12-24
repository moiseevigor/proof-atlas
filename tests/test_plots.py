import copy
import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas.bridges import case_theorem, compile_bridge, validate_bridge
from proof_atlas.premise_map import inventory
from proof_atlas.starter import init


class PlotsTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        init(self.root, example="plots")
        evidence = json.loads((self.root / "atlas.config.json").read_bytes())["replayEvidence"]
        self.guide = json.loads(evidence["guide"])
        self.bridge = self.guide["bridge"]
        self.plan = self.bridge["plan"]
        self.terms = json.loads((self.root / "atlas.json").read_bytes())
        self.report = json.loads(evidence["report"])

    def test_histories(self):
        counts = inventory(self.root)["counts"]
        self.assertEqual(
            (counts["guided"], counts["guided_elsewhere"], counts["without_proposal"]), (3, 3, 0)
        )
        possible = {
            (b, l, g, 50 - b - l - g)
            for b in range(51)
            for l in range(51 - b)
            for g in range(51 - b - l)
            if b + l == 30 and b + g == 40
        }
        self.assertEqual(set(map(tuple, self.plan["cases"]["rows"])), possible)
        self.assertEqual({g for b, l, g, n in possible}, set(range(10, 21)))
        self.assertEqual({l + g for b, l, g, n in possible}, set(range(10, 31, 2)))
        self.assertIn(case_theorem(self.plan), self.bridge["source"])

    def test_invalid_assignments(self):
        for rows in [[], [[1]], [[1, 2, -1, 4]], [[True, 1, 1, 1]], [[0] * 4] * 2, [[2**53] * 4]]:
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                case_theorem(dict(self.plan, cases=dict(self.plan["cases"], rows=rows)))
        self.plan["inputs"][0]["arguments"][0] = "missing"
        with self.assertRaises(ValueError):
            case_theorem(self.plan)

    def test_stale_table(self):
        for k in (0, 5, -1):
            altered = copy.deepcopy(self.bridge)
            altered["plan"]["cases"]["rows"].pop(k)
            with self.assertRaisesRegex(ValueError, "source mismatch"):
                validate_bridge(altered, self.guide["entries"], self.terms, self.report)

    def test_no_external_objects_for_source(self):
        with self.assertRaisesRegex(ValueError, "only for a library"):
            compile_bridge(self.root, None, None, self.root, "lean")
