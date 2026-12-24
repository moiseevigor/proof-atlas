from pathlib import Path
import tempfile
from unittest import TestCase

from proof_atlas.call_types import checked, selected
from proof_atlas import starter
import json


class CallTypesTest(TestCase):
    def setUp(self):
        self.steps = [dict(origin=1, target=0, route="value/body/fn/fn")]
        self.calls = [dict(arguments=[dict(expected="P", actual="P"), dict(expected="f x", actual="y")])]

    def test_position_and_order(self):
        result = checked(self.steps, self.calls)[0]
        self.assertEqual([x["path"] for x in result["arguments"]], ["value/body/fn/arg", "value/body/arg"])
        self.assertEqual(result["origin"], 1)
        self.assertEqual(result["arguments"][1]["actual"], "y")

    def test_missing_and_empty(self):
        with self.assertRaises(ValueError):
            checked(self.steps, [])
        with self.assertRaises(ValueError):
            checked(self.steps, [dict(arguments=[])])
        self.calls[0]["arguments"][0]["actual"] = " "
        with self.assertRaises(ValueError):
            checked(self.steps, self.calls)

    def test_shared_steps(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "data"
            starter.init(root, example="weighing-modules")
            terms = json.loads((root / "atlas.json").read_bytes())
            steps = selected(root, terms)
            self.assertEqual(sum(map(len, steps)), 4)
            self.assertEqual(steps[4][0]["target"], 3)
            terms[1]["name"] = terms[0]["name"]
            with self.assertRaises(ValueError):
                selected(root, terms)
