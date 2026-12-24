import unittest
from proof_atlas.detections import derive


def model(a, b, c, d):
    table = f"|Row|A|B|\n|---|---|---|\n|One|0/1|0/1|\n|Two|{a}/{b-1}|{c}/{d-1}|"
    return derive(
        dict(id="claim", missed_detections="counts", rests_on=["counts"]), {"counts": dict(excerpt=table)}, 3
    )


class DetectionTests(unittest.TestCase):
    def test_integer_frontier(self):
        for b in range(2, 10):
            for d in range(2, 10):
                for a in range(b):
                    for c in range(1, d):
                        if a * d >= c * b:
                            continue
                        spec = model(a, b, c, d)[0]["detection_model"]
                        xs = range(b - a + 1)
                        self.assertEqual(spec["first"], min(x for x in xs if (a + x) * d >= c * b))
                        self.assertEqual(spec["reverse"], min(x for x in xs if (a + x) * d > c * b))

    def test_invalid(self):
        for args in [(1, 2, 2, 4), (1, 3, 1, 4), (0, 3, 4, 4), (1, 1, 2, 5), (0, 2**31, 1, 5)]:
            with self.assertRaises(ValueError):
                model(*args)
        with self.assertRaisesRegex(ValueError, "rests_on"):
            derive(dict(id="q", missed_detections="q"), {}, 0)

    def test_row_intervals(self):
        from itertools import product

        table = "|Row|A|B|\n|---|---|---|\n|One|0/1|1/2|\n|Two|1/1|2/3|\n|Three|1/4|3/4|"
        spec, _ = derive(
            dict(id="claim", missed_detections="counts", rests_on=["counts"], certify_allocations=True),
            {"counts": dict(excerpt=table)},
            3,
        )
        spans = [item["lean"] for item in spec["alignment"][6:]]
        self.assertEqual(len(set(spans)), 6)
        for i, caps in enumerate([[1, 0, 3], [1, 1, 1]]):
            for j, cap in enumerate(caps):
                suffix = f"n{2*j+i} - {sum(caps)-cap} ≤ k{2*j+i} ∧ k{2*j+i} ≤ min n{2*j+i} {cap})"
                self.assertTrue(spans[3 * i + j].endswith(suffix))
                for total in range(sum(caps) + 2):
                    feasible = {u[j] for u in product(*(range(v + 1) for v in caps)) if sum(u) == total}
                    self.assertEqual(
                        feasible, set(range(max(0, total - sum(caps) + cap), min(total, cap) + 1))
                    )

    def test_invalid_certification(self):
        from proof_atlas.manuscript import generator

        for s in [dict(certify_allocations=True), dict(missed_detections="a", certify_allocations=1)]:
            with self.assertRaisesRegex(ValueError, "certify_allocations"):
                generator(s, {})
