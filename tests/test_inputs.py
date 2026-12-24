import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas import manuscript, starter
from proof_atlas.inputs import input_report, inputs, inspect_inputs, mapped_inputs
from proof_atlas.tracing import source_routes


class InputTests(unittest.TestCase):
    def setUp(self):
        base = Path(__file__).resolve().parents[1] / "examples"
        self.source = manuscript.Manuscript((base / "probe.tex").read_bytes())
        self.paper = manuscript.anchor(json.loads((base / "probe.json").read_bytes()), self.source)
        self.formal = json.loads(Path(starter.__file__).with_name("warming.json").read_bytes())
        self.packet = self.formal["rise"]["packet"]

    def test_revision_and_inputs(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "atlas"
            starter.build(self.paper, root, formal=self.formal, manuscript=self.source)
            rows = inspect_inputs(root, 0)["inputs"]
            self.assertEqual([x["references"] for x in rows], [3, 2, 1, 1])
            self.assertNotIn("premises", rows[0])
            self.assertEqual(rows[2]["premises"], ["readings", "error"])
            candidate = Path(tmp) / "new.tex"
            candidate.write_bytes(self.source.raw)
            self.assertEqual(manuscript.compare(root, candidate)["excerpts"][2]["input_reviews"], [])
            candidate.write_bytes(self.source.raw.replace(b"$0.2", b"$0.3"))
            result = manuscript.compare(root, candidate)["excerpts"][2]
            self.assertEqual(result["status"], "same-line")
            self.assertEqual([r["paths"] for r in result["input_reviews"]], [[["rise", "error"]]] * 2)
            self.assertEqual(
                [r["first_use"] for r in result["input_reviews"]],
                ["value/body/body/body/body/fn/arg/fn/arg", "value/body/body/body/body/arg"],
            )

    def test_local_definition_cannot_capture_input(self):
        # The second type refers to the first binder, past one proof-only let.
        p = dict(
            kind=[4, 0, 0, 7, 7, 6, 8, 6],
            children=[[], [], [], [1, 0], [0, 3], [2, 1], [0, 0, 5], [0, 6]],
            payloads=[
                {},
                dict(index=0),
                dict(index=1),
                dict(binderName="h"),
                dict(binderName="x"),
                {},
                {},
                {},
            ],
            type=4,
            value=7,
        )
        row = inputs(p)[1]
        self.assertEqual(row["match"], "aligned")
        self.assertEqual(row["binder"], "value/body/body")
        self.assertEqual(row["first_use"], "value/body/body/body")
        p["children"][5][0] = 1
        self.assertIsNone(inputs(p)[1]["binder"])

    def test_let_flag_only(self):
        p = dict(
            kind=[4, 4, 8, 8, 7, 6],
            children=[[], [], [0, 0, 0], [0, 0, 0], [2, 0], [3, 0]],
            payloads=[
                {},
                dict(name="other"),
                dict(nondep=True),
                dict(nondep=False),
                dict(binderName="x"),
                {},
            ],
            type=4,
            value=5,
        )
        self.assertEqual(inputs(p)[0]["match"], "aligned")
        p["children"][3][1] = 1
        self.assertIsNone(inputs(p)[0]["match"])

    def test_exists_requires_same_motive(self):
        p = dict(
            kind=[4, 4, 0, 7, 6, 6, 6, 6, 5, 5, 5, 5, 5],
            children=[
                [],
                [],
                [],
                [0, 0],
                [0, 3],
                [0, 2],
                [0, 5],
                [0, 6],
                [1, 0],
                [8, 0],
                [9, 4],
                [10, 0],
                [11, 7],
            ],
            payloads=[{}, dict(name="Exists.casesOn"), dict(index=0), dict(binderName="x")] + [{}] * 9,
            type=3,
            value=12,
        )
        row = inputs(p)[0]
        self.assertEqual(row["branch"], "value")
        self.assertEqual(row["binder"], "value/arg/body/body")
        p["children"][4][1] = 2
        self.assertIsNone(inputs(p)[0]["match"])
        p["children"][4][1] = 3
        p["payloads"][1]["name"] = "Other.casesOn"
        self.assertIsNone(inputs(p)[0]["match"])

    def test_direct_constant_never_gets_a_reference_count(self):
        p = dict(
            kind=[4, 7, 4],
            children=[[], [0, 0], []],
            payloads=[{}, dict(binderName="x"), dict(name="helper")],
            type=1,
            value=2,
        )
        report = input_report(p)
        self.assertEqual(
            report["result"], dict(statement="type", proof="value", head="value", name="helper", arity=0)
        )
        self.assertIsNone(report["inputs"][0]["references"])

    def test_transport_orientation(self):
        # The result type is present in just one argument slot.
        p = dict(
            kind=[4, 7, 4, 10, 5, 5, 5, 5],
            children=[[], [0, 0], [], [1], [2, 3], [4, 0], [5, 0], [6, 0]],
            payloads=[{}, dict(binderName="x"), dict(name="Eq.mpr")] + [{}] * 5,
            type=1,
            value=7,
        )
        result = input_report(p)["result"]
        self.assertEqual(result["target"], "value/fn/fn/fn/arg/expr")
        self.assertEqual(result["transported"], "value/arg")
        self.assertEqual(result["equality"], "value/fn/arg")
        p["payloads"][2]["name"] = "Eq.mp"
        self.assertNotIn("target", input_report(p)["result"])
        p["children"][4][1] = 0
        p["children"][5][1] = 3
        self.assertEqual(input_report(p)["result"]["target"], "value/fn/fn/arg/expr")
        p["payloads"][2]["name"] = "Other.Eq.mp"
        self.assertNotIn("target", input_report(p)["result"])

    def test_unmatched_and_unused_differ(self):
        p = dict(
            kind=[4, 7, 6],
            children=[[], [0, 0], [0, 0]],
            payloads=[dict(name="A"), dict(binderName="x"), {}],
            type=1,
            value=2,
        )
        self.assertEqual(inputs(p)[0]["references"], 0)
        self.assertIsNone(inputs(p | dict(value=0))[0]["references"])

    def test_shared_let_and_shadowing(self):
        # The same index inside the let body refers to the local, outside to x.
        p = dict(
            kind=[4, 0, 8, 7, 6],
            children=[[], [], [0, 1, 1], [0, 0], [0, 2]],
            payloads=[{}, dict(index=0), {}, dict(binderName="x"), {}],
            type=3,
            value=4,
        )
        row = inputs(p)[0]
        self.assertEqual(row["references"], 1)
        self.assertEqual(row["first_use"], "value/body/value")
        p["payloads"][1]["index"] = 1
        with self.assertRaisesRegex(ValueError, "Unbound"):
            inputs(p)

    def test_large_shared_expression(self):
        p = dict(
            kind=[4, 0, 7],
            children=[[], [], [0, 0]],
            payloads=[{}, dict(index=0), dict(binderName="x")],
            type=2,
        )
        n = 1
        for _ in range(60):
            p["children"].append([n, n])
            p["kind"].append(5)
            n = len(p["kind"]) - 1
        p["children"].append([0, n])
        p["kind"].append(6)
        p["value"] = len(p["kind"]) - 1
        self.assertEqual(inputs(p)[0]["references"], 2**60)

    def test_reject_conclusion_and_undeclared_premise(self):
        s = self.paper["statements"][-1]
        routes = source_routes(self.packet)
        for span, premises in [
            ("before < after", ["error"]),
            ("(202 : Int) < 204", ["error"]),
            ("first : before ≤ 202", ["bogus"]),
            ("first : before ≤ 202", []),
        ]:
            with self.assertRaises(ValueError):
                mapped_inputs(s | dict(alignment=[dict(lean=span, premises=premises)]), self.packet, routes)
