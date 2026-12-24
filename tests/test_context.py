import gzip
import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas import starter, study
from proof_atlas.context import inspect_route, logical_context


class ContextTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "atlas"
        starter.init(self.root, example="expansion")
        self.plan = study.read_plan("expansion")

    def test_negated_comparison(self):
        focus = self.plan["formal"][1]["focus"][-1]
        result = inspect_route(self.root, 1, focus["route"])
        self.assertEqual(result["node"], focus["node"])
        self.assertEqual(
            [x["kind"] for x in result["frames"]], ["exists", "exists", "and", "and", "and", "and", "not"]
        )
        negation = result["frames"][-1]
        self.assertEqual(negation["route"] + "/arg", focus["route"])
        packet = json.loads(gzip.decompress((self.root / "terms/1.gz").read_bytes()))
        fn, arg = packet["children"][negation["node"]]
        self.assertEqual(packet["payloads"][fn]["name"], "Not")
        self.assertEqual(arg, focus["node"])
        packet["payloads"][fn]["name"] = "Custom.Not"
        frames = logical_context(packet, focus["route"])["frames"]
        self.assertEqual(frames[-1]["kind"], "opaque")

    def test_context_is_occurrence_specific(self):
        # And P (Not P) shares the very same expression for P.
        packet = dict(
            type=5,
            kind=[4, 4, 4, 5, 5, 5],
            payloads=[dict(name=n) for n in ["And", "Not", "P"]] + [{}] * 3,
            children=[[], [], [], [0, 2], [1, 2], [3, 4]],
        )
        left = logical_context(packet, "type/fn/arg")
        right = logical_context(packet, "type/arg/arg")
        self.assertEqual(left["node"], right["node"])
        self.assertEqual([x["label"] for x in left["frames"]], ["∧ Left"])
        self.assertEqual([x["label"] for x in right["frames"]], ["∧ Right", "¬ Negated"])
        with self.assertRaises(ValueError):
            logical_context(packet, "type/arg/domain")

    def test_let_projection_and_applied_head(self):
        # let h := @And.left P Q (lemma P)
        packet = dict(
            type=9,
            kind=[4] * 4 + [5] * 4 + [4, 8],
            payloads=[dict(name=n) for n in ["And.left", "P", "Q", "lemma"]]
            + [{}] * 4
            + [dict(name="a"), dict(declName="h")],
            children=[[], [], [], [], [0, 1], [4, 2], [3, 1], [5, 6], [], [1, 7, 8]],
        )
        context = logical_context(packet, "type/value/arg/fn")
        self.assertEqual(context["node"], 3)
        self.assertEqual([x["kind"] for x in context["frames"]], ["let", "projection", "application"])
        self.assertEqual(context["frames"][1]["label"], "Take left conjunct")

    def test_inputs_and_proof(self):
        focus = self.plan["formal"][0]["focus"]
        domain = inspect_route(self.root, 0, focus[0]["route"])
        target = inspect_route(self.root, 0, focus[-1]["route"])
        self.assertEqual(domain["frames"][-1]["kind"], "domain")
        self.assertEqual([x["kind"] for x in target["frames"]], ["forall"] * 4)
        self.assertEqual(inspect_route(self.root, 0, "value")["frames"][0]["kind"], "proof")
        with self.assertRaises(ValueError):
            inspect_route(self.root, -1, "type")

    def test_transfer_study(self):
        article, lean, geometry = [study.prepare(self.root, self.plan, m) for m in study.MODES]
        for version in [article, lean, geometry]:
            self.assertEqual(version["passages"], article["passages"])
            self.assertEqual(version["questions"], article["questions"])
            page = study.render(version)
            for task in self.plan["tasks"]:
                self.assertNotIn(task["rubric"], page)
            self.assertNotIn("69.92", page)
            self.assertNotIn('"expected":', page)
        self.assertFalse(article["formal"])
        self.assertNotIn("focus", lean["formal"][0])
        self.assertEqual(geometry["formal"][2]["focus"][-1]["frames"][-1]["kind"], "not")
