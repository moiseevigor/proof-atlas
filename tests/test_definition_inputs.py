import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from proof_atlas.inputs import inputs, inspect_inputs
from proof_atlas.starter import init


class DefinitionInputs(unittest.TestCase):
    def setUp(self):
        # ∀ x, let y := x; ∀ h : y, ...   vs   fun x => let z := x; fun h => h
        self.q = dict(
            kind=[4, 4, 0, 0, 7, 8, 7, 6, 8, 6],
            children=[[], [], [], [], [2, 0], [0, 2, 4], [0, 5], [2, 2], [0, 2, 7], [0, 8]],
            payloads=[
                dict(name="C"),
                dict(name="D"),
                dict(index=0),
                dict(index=1),
                dict(binderName="h"),
                dict(declName="y"),
                dict(binderName="x"),
                {},
                dict(declName="z"),
                {},
            ],
            type=6,
            value=9,
        )

    def test_definitions_do_not_consume_arguments(self):
        first, second = inputs(self.q)
        self.assertNotIn("definitions", first)
        self.assertEqual(second["definitions"], [dict(statement="type/body/value", proof="value/body/value")])
        self.assertEqual(second["statement"], "type/body/body/domain")
        self.assertEqual(second["first_use"], "value/body/body/body")

    def test_changed_type_or_value_stops_pairing(self):
        for slot in (0, 1):
            with self.subTest(slot=slot):
                self.q["children"][8] = [0, 2, 7]
                self.q["children"][8][slot] = 1
                row = inputs(self.q)[1]
                self.assertIsNone(row["binder"])
                self.assertIsNone(row["references"])
                self.assertEqual(row["statement"], "type/body/body/domain")

    def test_wrong_outer_binding(self):
        self.q["children"][7][0] = 3
        self.assertIsNone(inputs(self.q)[1]["binder"])

    def test_missing_definition(self):
        self.q["children"][9][1] = 7
        self.assertIsNone(inputs(self.q)[1]["binder"])

    def test_extra_local_cannot_capture_shared_definition(self):
        # Insert a proof-only let before x, then use it in the definition of z.
        self.q["kind"].append(8)
        self.q["children"].append([0, 0, 9])
        self.q["payloads"].append(dict(declName="x"))
        self.q["value"] = 10
        self.assertEqual(inputs(self.q)[1]["binder"], "value/body/body/body")
        self.q["children"][8][1] = 3
        self.assertIsNone(inputs(self.q)[1]["binder"])

    def test_manuscript_after_two_lets(self):
        with TemporaryDirectory() as d:
            init(Path(d), example="probe-errors")
            rows = inspect_inputs(d, 0)["inputs"]
            self.assertEqual(len(rows), 4)
            self.assertEqual([r["span"] for r in rows[2:]], ["noonError.natAbs ≤ 2", "laterError.natAbs ≤ 2"])
            for r in rows[2:]:
                self.assertEqual(len(r["definitions"]), 2)
                self.assertEqual(r["premises"], ["readings", "error"])
                self.assertEqual(r["references"], 1)
