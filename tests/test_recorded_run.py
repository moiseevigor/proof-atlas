from itertools import product
import unittest

from proof_atlas.recorded_run import fit, resolve


class RunTests(unittest.TestCase):
    def setUp(self):
        self.record = dict(
            digest="edition", plan=dict(shared_offset=True, observed=[[0, 204]], differences=[[2, 204, 201]])
        )
        self.request = dict(measurement="edition", offset=2, error=0, readings=[[0, 204], [2, 203]])

    def test_repeated(self):
        result = resolve(self.record, dict(self.request, readings=[[2, 202], [2, 204], [2, 202]]))
        self.assertEqual(result["A"], dict(interval=None, minimum=1, conflict=[0, 1]))
        self.assertEqual(result["B"], dict(interval=None, minimum=1, conflict=[1]))

    def test_validation(self):
        for changed in [
            dict(result={}),
            dict(error=True),
            dict(offset=-1),
            dict(measurement="other"),
            dict(readings=[]),
            dict(readings=[[0, True]]),
            dict(readings=[[10, 203]]),
            dict(readings=[[0, 204]] * 33),
        ]:
            with self.assertRaises(ValueError):
                resolve(self.record, dict(self.request, **changed))

    def test_boundaries(self):
        self.assertEqual(fit([-2, 1], 3, 2), dict(interval=[-1, 0], minimum=2, conflict=[]))
        self.assertEqual(fit([-2, 2], 3, 2), dict(interval=[0, 0], minimum=2, conflict=[]))
        self.assertEqual(fit([2 * 10**9], 10**9, 10**9)["interval"], [10**9, 10**9])

    def test_exhaustive(self):
        for residuals in product(range(-4, 5), repeat=3):
            for c in range(4):
                need = {u: max(abs(r - u) for r in residuals) for u in range(-c, c + 1)}
                for e in range(4):
                    result = fit(residuals, c, e)
                    self.assertEqual(result["minimum"], min(need.values()))
                    offsets = [u for u in need if need[u] <= e]
                    self.assertEqual(result["interval"], [min(offsets), max(offsets)] if offsets else None)
                    conflict = result["conflict"]
                    if offsets:
                        self.assertFalse(conflict)
                    else:
                        self.assertTrue(all(any(abs(residuals[i] - u) > e for i in conflict) for u in need))
                        single = any(all(abs(r - u) > e for u in need) for r in residuals)
                        self.assertEqual(len(conflict), 1 if single else 2)
