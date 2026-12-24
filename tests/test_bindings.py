"""Small expanded trees provide an independent oracle for compressed scope search."""

import json
import gzip
from pathlib import Path
import tempfile
import unittest

from proof_atlas.bindings import binding, contrasts
from proof_atlas import starter
from proof_atlas.context import inspect_route
from proof_atlas.tracing import PORTS


def expanded(packet):
    leaves = {}

    def walk(node, route, scope):
        kind = packet["kind"][node]
        if kind == 0:
            level = packet["payloads"][node]["index"]
            leaves[route] = (node, level, scope[level])
        for port, child in zip(PORTS[kind], packet["children"][node], strict=True):
            walk(child, route + "/" + port, [route, *scope] if port == "body" else scope)

    for root in ("type", "value"):
        walk(packet[root], root, [])
    return leaves


def compare_all(packet):
    leaves = expanded(packet)
    rows = []
    for route, (node, index, binder) in leaves.items():
        report = contrasts(packet, route)
        assert report["selected"]["binder"] == binder
        ordered = sorted(leaves, key=lambda p: p.split("/")[0] != route.split("/")[0])
        same_node = next((p for p in ordered if leaves[p][0] == node and leaves[p][2] != binder), None)
        same_binder = next((p for p in ordered if leaves[p][1] != index and leaves[p][2] == binder), None)
        for key, path in [("same_node", same_node), ("same_binder", same_binder)]:
            assert (report[key] or {}).get("route") == path, (route, key, path)
        rows.append(report)
    return rows


class BindingTest(unittest.TestCase):
    def test_published_se2(self):
        path = (
            Path(__file__).resolve().parents[1]
            / "tests/fixtures/jacobi-pos.json.gz"
        )
        p = json.loads(gzip.decompress(path.read_bytes()))
        p["type"], p["value"] = p["roots"]
        self.assertEqual(p["declaration"]["name"], "JacobiCore.E_pos")
        self.assertTrue(compare_all(p))
        a = binding(p, "type/body/arg/arg")
        b = binding(p, "value/body/body/arg")
        c = binding(p, "value/body/value/fn/fn/fn/arg")
        d = binding(p, "value/body/body/fn/fn/fn/arg/arg/fn/arg")
        self.assertEqual((a["node"], b["node"], c["node"], d["node"]), (17, 17, 17, 42))
        self.assertEqual([x["binder"] for x in [a, b, c, d]], ["type", "value/body", "value", "value"])
        self.assertEqual(b["kind"], "let")
        self.assertEqual(b["domain"], "value/body/type")

    def test_shared_binder_node(self):
        p = dict(
            type=3,
            value=0,
            kind=[4, 0, 6, 5],
            children=[[], [], [0, 1], [2, 2]],
            payloads=[{}, dict(index=0), dict(binderName="x"), {}],
        )
        self.assertEqual(len(compare_all(p)), 2)
        r = contrasts(p, "type/arg/body")
        self.assertEqual(r["same_node"]["binder"], "type/fn")
        self.assertIsNone(r["same_binder"])
        for bad in [True, -1, 1]:
            p["payloads"][1]["index"] = bad
            with self.assertRaises(ValueError):
                contrasts(p, "type/arg/body")

    def test_exponential_sharing(self):
        p = dict(type=1, value=0, kind=[4, 0], children=[[], []], payloads=[{}, dict(index=0)])
        for n in range(1, 81):
            p["kind"].append(5)
            p["children"].append([n, n])
            p["payloads"].append({})
        p["type"] = 82
        p["kind"].append(7)
        p["children"].append([0, 81])
        p["payloads"].append(dict(binderName="x"))
        r = contrasts(p, "type/body" + "/arg" * 80)
        self.assertIsNone(r["same_node"])
        self.assertIsNone(r["same_binder"])

    def test_selected_packet(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder) / "article"
            starter.init(root, example="reversals")
            route = "type/body/body/body/body/value/body/value/arg/fn"
            report = inspect_route(root, 0, route, bindings=True)["bindings"]
            self.assertEqual(report["selected"]["name"], "trim")
            self.assertEqual(report["same_node"]["name"], "space")
            self.assertEqual(report["same_binder"]["index"], 3)
            with self.assertRaisesRegex(ValueError, "bound variable"):
                inspect_route(root, 0, "type", bindings=True)
