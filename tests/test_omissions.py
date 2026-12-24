from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas.attachment import unpack
from proof_atlas.omissions import candidates
from proof_atlas.project import validate
from proof_atlas.replay import checked_report, packet
from proof_atlas.starter import init


class OmissionTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        init(self.root, example="identity")
        self.manifest, _, self.report = unpack(
            json.loads((self.root / "atlas.config.json").read_bytes()), validate(self.root, packets=True)
        )
        self.row = self.report["results"][0]

    def test_identity(self):
        checked_report(self.root, self.manifest, self.report)
        (test,) = self.row["omissions"]
        self.assertIn("sameSample →", test["original"])
        self.assertNotIn("sameSample →", test["without"])
        self.assertEqual(self.row["inputs"][test["position"]]["premises"][0]["id"], "error")
        self.assertEqual(test["binder"], "value/body/body/body")

    def test_report_changes(self):
        for key, value in [("route", "type/domain"), ("binder", "value"), ("without", ""), ("position", 1)]:
            altered = deepcopy(self.report)
            altered["results"][0]["omissions"][0][key] = value
            with self.assertRaises(ValueError):
                checked_report(self.root, self.manifest, altered)
        self.row["omissions"] = []
        with self.assertRaises(ValueError):
            checked_report(self.root, self.manifest, self.report)

    def test_exclude_instances_parameters_and_used_hypotheses(self):
        q = packet(self.root, 0, {"sha": self.row["packet"]})
        roles = self.row["inputs"]
        for field in ("instance", "proposition"):
            changed = deepcopy(roles)
            changed[3][field] = not changed[3][field]
            self.assertEqual(candidates(q, changed), [])

    def test_statement_dependency_and_nested_shadowing(self):
        # A local inner variable may have index zero without referring to the outer input.
        q = dict(
            kind=[4, 0, 0, 7, 6, 7, 6],
            children=[[], [], [], [0, 1], [0, 1], [0, 3], [0, 4]],
            payloads=[{}, dict(index=0), dict(index=1), {}, {}, {}, {}],
            type=5,
            value=6,
        )
        roles = [dict(route="type/domain", proposition=True, instance=False)]
        self.assertEqual(len(candidates(q, roles)), 1)
        for node in (3, 4):
            altered = deepcopy(q)
            altered["children"][node][1] = 2
            self.assertEqual(candidates(altered, roles), [])
