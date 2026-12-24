import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas import starter, study
from proof_atlas.tracing import instrument, source_routes


class TracingTest(unittest.TestCase):
    def setUp(self):
        self.packet = json.loads(Path(starter.__file__).with_name("warming.json").read_text())["rise"][
            "packet"
        ]

    def test_swapping_distinct_hypotheses(self):
        with tempfile.TemporaryDirectory() as tmp:
            project = Path(tmp) / "temperature"
            starter.init(project)
            plan = study.read_plan("temperature")
            a, b, _ = plan["formal"][0]["focus"]
            a["span"], b["span"] = b["span"], a["span"]
            with self.assertRaisesRegex(ValueError, "does not trace"):
                study.prepare(project, plan, "geometry")

    def test_one_node_two_proof_uses(self):
        paths = source_routes(self.packet)
        gap = paths["(202 : Int) < 204"]
        self.assertEqual(len(gap), 2)
        self.assertEqual(set(gap.values()), {44})
        for route in gap:
            self.assertTrue(route.startswith("value/"))
            self.assertEqual(study.focus_node(self.packet, route), 44)
        self.assertEqual(paths["before < after"], {"type/body/body/body/body": 28})

    def test_changed_marker_source(self):
        self.packet["trace"]["packet"]["lean"] += " "
        with self.assertRaisesRegex(ValueError, "Instrumented source"):
            source_routes(self.packet)

    def test_bound_variable_change(self):
        z = self.packet["trace"]["packet"]
        i = z["kind"].index(0)
        z["payloads"][i]["index"] += 1
        with self.assertRaisesRegex(ValueError, "erasure changed"):
            source_routes(self.packet)

    def test_bad_anchors(self):
        for spans in [["x"], ["x < x", "< x"], ["absent"]]:
            with self.assertRaises(ValueError):
                instrument("x < x", spans)

    def test_wrong_port_order(self):
        z = self.packet["trace"]["packet"]
        z["children"][z["type"]].reverse()
        with self.assertRaisesRegex(ValueError, "erasure changed"):
            source_routes(self.packet)
