import unittest

from proof_atlas.axiom_routes import checked, routes


class AxiomTests(unittest.TestCase):
    def setUp(self):
        # The same reference occurs deep in the first branch and immediately in the second.
        self.packet = dict(
            type=2,
            value=3,
            kind=[4, 4, 5, 5],
            payloads=[dict(name="A"), dict(name="B"), None, None],
            children=[[], [], [0, 1], [2, 0]],
        )

    def test_shortest_per_root(self):
        self.assertEqual(routes(self.packet, "value"), {"A": "value/arg", "B": "value/fn/arg"})
        rows = checked(self.packet, ["propext"], {"A": ["propext"]})
        self.assertEqual(rows["groups"], [dict(axioms=["propext"], names=["A"])])
        self.assertEqual(checked(self.packet, [], {})["groups"], [])

    def test_ledger(self):
        for expected, deps in [
            ([], {"A": ["sorryAx"]}),
            (["propext"], {"C": ["propext"]}),
            (["propext", "Quot.sound"], {"B": ["propext"]}),
        ]:
            with self.assertRaisesRegex(ValueError, "archived axioms"):
                checked(self.packet, expected, deps)
