from unittest import TestCase
from proof_atlas.calls import arguments, outer_references


class CallTests(TestCase):
    def setUp(self):
        # fun x => f x c
        self.caller = dict(
            value=5,
            kind=[4, 0, 4, 5, 5, 6],
            children=[[], [], [], [0, 1], [3, 2], [2, 4]],
            payloads=[dict(name="f"), dict(index=0), dict(name="c"), {}, {}, {}],
        )
        # let y := c in ∀ a, metadata (∀ b, c)
        self.callee = dict(
            name="f",
            type=4,
            kind=[4, 7, 10, 7, 8],
            children=[[], [0, 0], [1], [0, 2], [0, 0, 3]],
            payloads=[{}, dict(binderName="b"), {}, dict(binderName="a"), {}],
        )
        self.route = "value/body/fn/fn"

    def test_positions(self):
        result = arguments(self.caller, self.callee, self.route)
        self.assertEqual(
            result["rows"],
            [
                dict(name="a", domain="type/body/domain", argument="value/body/fn/arg", binder="value"),
                dict(
                    name="b",
                    domain="type/body/body/expr/domain",
                    argument="value/body/arg",
                    binder=None,
                    references=[],
                ),
            ],
        )
        self.assertFalse(result["remaining"])
        self.assertEqual(result["trailing"], [])

    def test_partial_and_extra(self):
        self.caller["children"][5][1] = 3
        self.assertTrue(arguments(self.caller, self.callee, "value/body/fn")["remaining"])
        self.callee["type"] = 0
        self.assertEqual(arguments(self.caller, self.callee, "value/body/fn")["trailing"], ["value/body/arg"])

    def test_no_crossing(self):
        self.caller["kind"][3] = 10
        self.caller["children"][3] = [0]
        result = arguments(self.caller, self.callee, "value/body/fn/expr")
        self.assertEqual(result["rows"], [])
        self.assertTrue(result["remaining"])

    def test_role_binding(self):
        role = dict(
            route="type/body/domain", name="a", branch="", proposition=True, instance=False, display="P"
        )
        result = arguments(self.caller, self.callee, self.route, [role])
        self.assertEqual(result["rows"][0]["role"], "hypothesis")
        with self.assertRaisesRegex(ValueError, "reported binder"):
            arguments(self.caller, self.callee, self.route, [dict(role, name="b")])
        self.caller["payloads"][1]["index"] = 1
        with self.assertRaisesRegex(ValueError, "outside"):
            arguments(self.caller, self.callee, self.route)

    def test_shared_variable_under_let_and_lambda(self):
        # The same #0 points outside in the let value and lambda domain,
        # and inside in their bodies. #2 under both binders escapes.
        packet = dict(
            kind=[0, 0, 5, 6, 8],
            children=[[], [], [0, 1], [0, 2], [0, 0, 3]],
            payloads=[dict(index=0), dict(index=2), {}, {}, {}],
        )
        self.assertEqual(
            outer_references(packet, 4, "arg", ["x"]), [dict(binder="x", first="arg/type", count="3")]
        )
        packet["payloads"][1]["index"] = 3
        with self.assertRaisesRegex(ValueError, "outside"):
            outer_references(packet, 4, "arg", ["x"])

    def test_count_expanded_occurrences_without_expanding(self):
        packet = dict(
            kind=[0] + [5] * 80, children=[[]] + [[i, i] for i in range(80)], payloads=[dict(index=0)]
        )
        self.assertEqual(
            outer_references(packet, 80, "arg", ["x"]),
            [dict(binder="x", first="arg" + "/fn" * 80, count=str(2**80))],
        )
        packet["children"][79][0] = 80
        with self.assertRaisesRegex(ValueError, "graph"):
            outer_references(packet, 80, "arg", ["x"])

    def test_reachable_let_values_only(self):
        # fun x => let a := x; let b := a; let unused := b; f b b
        # All three values share the #0 node, each in a different scope.
        caller = dict(
            value=9,
            kind=[4, 0, 0, 4, 5, 5, 8, 8, 8, 6],
            children=[[], [], [], [], [0, 2], [4, 2], [3, 1, 5], [3, 1, 6], [3, 1, 7], [3, 8]],
            payloads=[dict(name="f"), dict(index=0), dict(index=1), {}, {}, {}, {}, {}, {}, {}],
        )
        result = arguments(caller, self.callee, "value/body/body/body/body/fn/fn")
        a = "value/body"
        b = a + "/body"
        self.assertEqual(
            result["definitions"],
            {
                b: [dict(binder=a, first=b + "/value", count="1")],
                a: [dict(binder="value", first=a + "/value", count="1")],
            },
        )
        self.assertEqual([r["binder"] for r in result["rows"]], [b, b])
