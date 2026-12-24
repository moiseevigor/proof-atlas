from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas.attachment import unpack
from proof_atlas.inputs import inspect_inputs
from proof_atlas.project import validate
from proof_atlas.replay import checked_report
from proof_atlas.starter import init


class ReturnedTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        init(self.root, example="returned")
        self.manifest, _, self.report = unpack(
            json.loads((self.root / "atlas.config.json").read_bytes()), validate(self.root, packets=True)
        )

    def test_application(self):
        first, second = self.report["results"]
        self.assertIsNone(first["returned"])
        item = second["returned"]
        self.assertEqual(item["conclusion"], "before < after")
        self.assertNotEqual(item["required"], item["inferred"])
        self.assertEqual(item["domains"], [r["route"] for r in second["inputs"]])
        self.assertEqual(
            [r["display"] for r in second["inputs"]][-2:],
            ["(200 - before).natAbs ≤ 2", "(206 - after).natAbs ≤ 2"],
        )
        report = inspect_inputs(self.root, 1)
        self.assertEqual(report["result"]["name"], "separatedReadings")
        self.assertEqual(report["result"]["arity"], 4)
        self.assertTrue(all(r["references"] is None for r in report["inputs"]))

    def test_binding(self):
        for key, value in [
            ("domains", []),
            ("statement", "type/body"),
            ("proof", "value/fn"),
            ("conclusion", ""),
            ("required", " "),
            ("inferred", None),
        ]:
            with self.subTest(key=key):
                altered = deepcopy(self.report)
                altered["results"][1]["returned"][key] = value
                with self.assertRaises(ValueError):
                    checked_report(self.root, self.manifest, altered)

    def test_no_spurious_or_missing_returns(self):
        for i, j in [(0, 1), (1, 0)]:
            altered = deepcopy(self.report)
            altered["results"][i]["returned"] = altered["results"][j]["returned"]
            with self.assertRaises(ValueError):
                checked_report(self.root, self.manifest, altered)
