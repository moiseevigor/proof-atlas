import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas.manuscript import generator
from proof_atlas.project import validate
from proof_atlas.starter import init


class OverlapTests(unittest.TestCase):
    def test_rebuild_edition(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            init(root, example="overlap")
            validate(root, packets=True)
            data = json.loads((root / "annotations.json").read_bytes())
            claim = data["statements"][-1]
            self.assertTrue(claim["replacement_sensitivity"])
            self.assertEqual(len(claim["alignment"]), 5)
            self.assertIn("fewer than 87", claim["text"])
            self.assertIn("87 ≤ r", claim["alignment"][3]["lean"])
            self.assertIn("SurveyOverlap.joint", (root / "lean/ReplacementCounts2.lean").read_text())

    def test_invalid_recipe(self):
        for recipe in [dict(replacement_sensitivity=True), dict(paired_counts={}, replacement_sensitivity=1)]:
            with self.assertRaisesRegex(ValueError, "replacement_sensitivity"):
                generator(recipe, {})

    def test_marginal_and_joint_ranges(self):
        for n in range(1, 11):
            for r in range(n + 1):
                m = n - r
                # Generate raw tables first without using any of the interval formulas.
                feasible = {(a, b): set() for a in range(n + 1) for b in range(n + 1)}
                for p in range(m + 1):
                    for l in range(m - p + 1):
                        for g in range(m - p - l + 1):
                            for x in range(r + 1):
                                for y in range(r + 1):
                                    feasible[p + l + x, p + g + y].add((l, g))
                for (a, b), pairs in feasible.items():
                    lo = max(0, abs(a - b) - r)
                    hi = min(m, a + b, 2 * n - a - b)
                    self.assertEqual({l + g for l, g in pairs}, set(range(lo, hi + 1, 1 if r else 2)))
                    lower = max(0, b - r) - min(a, m)
                    upper = min(b, m) - max(0, a - r)
                    self.assertEqual({g - l for l, g in pairs}, set(range(lower, upper + 1)))
                    self.assertEqual((0, 0) in pairs, r >= abs(a - b))
                    self.assertEqual(
                        pairs,
                        {
                            (l, g)
                            for l in range(m + 1)
                            for g in range(m + 1)
                            if l + g <= m
                            and l <= a
                            and g <= b
                            and l + b <= n
                            and g + a <= n
                            and abs(a + g - b - l) <= r
                        },
                    )
