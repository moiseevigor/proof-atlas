from itertools import product, combinations
import unittest

from proof_atlas.design import resolve


class DesignTests(unittest.TestCase):
    def setUp(self):
        self.record = dict(
            digest="test",
            plan=dict(shared_offset=True, observed=[[0, 0]], differences=[[3, 0, 3], [6, 0, -3]]),
        )
        self.request = dict(measurement="test", labels=[0], offset=2, error=1)

    def test_extensions(self):
        for labels, extra in [([0], [3, 6]), ([3], [6]), ([0, 6], [3])]:
            result = resolve(self.record, dict(self.request, labels=labels))
            self.assertEqual(result["add"], extra)
        self.assertIsNone(resolve(self.record, dict(self.request, error=2))["add"])

    def test_bad_request(self):
        for change in (
            dict(offset=True),
            dict(offset=-1),
            dict(error=10**9 + 1),
            dict(labels=[0, 0]),
            dict(labels=[]),
            dict(labels=[3, 0]),
            dict(labels=[1]),
            dict(measurement="other"),
            dict(result={"add": []}),
            dict(result=None),
        ):
            with self.assertRaises(ValueError):
                resolve(self.record, dict(self.request, **change))

    def test_exhaustive(self):
        gaps = {0: 0, 3: -3, 6: 3}
        for c, e in product(range(4), repeat=2):

            def possible(ids):
                return any(
                    all(
                        set(range(gaps[i] + u - e, gaps[i] + u + e + 1)) & set(range(v - e, v + e + 1))
                        for i in ids
                    )
                    for u, v in product(range(-c, c + 1), repeat=2)
                )

            subsets = [list(ids) for k in range(1, 4) for ids in combinations(gaps, k)]
            good = [ids for ids in subsets if not possible(ids)]
            for labels in subsets:
                result = resolve(self.record, dict(self.request, offset=c, error=e, labels=labels))
                if labels in good:
                    sub = result["separate"]
                    self.assertFalse(possible(sub))
                    self.assertLessEqual(set(sub), set(labels))
                    self.assertEqual(len(sub), min(len(ids) for ids in good if set(ids) <= set(labels)))
                else:
                    extra = result["add"]
                    if not good:
                        self.assertIsNone(extra)
                    else:
                        self.assertFalse(possible(labels + extra))
                        self.assertEqual(len(extra), min(len(set(ids) - set(labels)) for ids in good))
