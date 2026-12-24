import tempfile
import unittest
from pathlib import Path

from proof_atlas.shared_inputs import groups, shared_inputs
from proof_atlas.starter import init


class SharedProofs(unittest.TestCase):
    def setUp(self):
        # fun h => pair (f h) (fun h => g h). Both occurrences share node 1.
        self.caller = dict(
            value=9,
            kind=[4, 0, 4, 5, 4, 5, 6, 5, 5, 6],
            children=[[], [], [], [2, 1], [], [4, 1], [0, 5], [0, 3], [7, 6], [0, 8]],
            payloads=[
                dict(name="pair"),
                dict(index=0),
                dict(name="f"),
                {},
                dict(name="g"),
                {},
                dict(binderName="h"),
                {},
                {},
                dict(binderName="h"),
            ],
        )
        self.callees = [
            dict(name=name, type=1, kind=[4, 7], children=[[], [0, 0]], payloads=[{}, dict(binderName="a")])
            for name in ("f", "g")
        ]
        self.records = [
            dict(
                inputs=[
                    dict(
                        route="type/domain",
                        name="a",
                        branch="",
                        proposition=True,
                        instance=False,
                        display="P",
                    )
                ]
            )
            for _ in range(2)
        ]
        self.targets = [(0, "value/body/fn/arg/fn"), (1, "value/body/arg/body/fn")]

    def compare(self):
        return groups(self.caller, self.targets, self.callees.__getitem__, self.records, lambda i: {})

    def test_shadow(self):
        self.assertEqual(self.compare(), [])
        self.caller["children"][5][1] = 10
        self.caller["kind"].append(0)
        self.caller["payloads"].append(dict(index=1))
        self.caller["children"].append([])
        (group,) = self.compare()
        self.assertEqual(group["binder"], "value")
        self.assertTrue(all(u["references"] is None for u in group["uses"]))
        self.records[1]["inputs"][0]["instance"] = True
        self.assertEqual(self.compare(), [])

    def test_distinct_targets(self):
        self.targets = [self.targets[0]] * 2
        self.assertEqual(self.compare(), [])

    def test_samples(self):
        with tempfile.TemporaryDirectory() as directory:
            init(Path(directory), example="samples")
            (group,) = shared_inputs(directory)["groups"]
            self.assertEqual((group["name"], group["origin"]), ("matched", 2))
            self.assertEqual(
                [(u["target"], u["references"], u["omitted"]) for u in group["uses"]],
                [(0, 0, True), (1, 1, False)],
            )

    def test_missing_report(self):
        with tempfile.TemporaryDirectory() as directory:
            init(Path(directory), example="order")
            with self.assertRaisesRegex(ValueError, "classified replay"):
                shared_inputs(directory)
