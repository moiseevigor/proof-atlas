import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from proof_atlas import starter
from proof_atlas.resolve_grid import diagnose, resolve, support, outside


class ResolveGridTests(unittest.TestCase):
    def setUp(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            starter.init(root, example="samples")
            ev = json.loads((root / "atlas.config.json").read_bytes())["replayEvidence"]
            self.grid = json.loads(ev["guide"])["grid"]
        self.request = dict(grid=self.grid["digest"], known=[None] * 4, required=[0])

    def test_equal_labels(self):
        answer = resolve(self.grid, self.request)
        self.assertEqual(answer["minimum"], [[0, 2, 3], [1, 2, 3]])
        self.assertEqual([len(answer[k]) for k in ("yes", "no")], [8, 22])

    def test_conflict(self):
        self.request["known"] = [0, 1, None, None]
        self.assertEqual(resolve(self.grid, self.request), dict(yes=[], no=[], minimum=[]))

    def test_label_conflict(self):
        self.request["known"] = [0, 1, None, None]
        data = diagnose(self.grid, self.request)
        self.assertEqual(data["core"], [0, 1, 2])
        self.assertEqual(data["witnesses"], [45, 0, 15])
        self.assertEqual({tuple(row["release"]) for row in data["nearest"]}, {(0,), (1,), (2,)})
        self.assertEqual(len(data["nearest"]), 45)
        resolve(self.grid, dict(self.request, diagnosis=data))
        data["nearest"].pop()
        with self.assertRaisesRegex(ValueError, "Saved conflict"):
            resolve(self.grid, dict(self.request, diagnosis=data))

    def test_simultaneous_conflicts(self):
        self.request.update(known=[0, 1, 2, 2], required=[0, 1, 2])
        info = diagnose(self.grid, self.request)
        self.assertEqual(min(len(r["release"]) for r in info["nearest"]), 3)
        self.assertLess(len(info["core"]), 7)

    def test_no_conflict(self):
        self.assertIsNone(diagnose(self.grid, self.request))

    def test_settled(self):
        self.request["required"] = [0, 1, 2]
        answer = resolve(self.grid, self.request)
        self.assertEqual(answer["minimum"], [[]])
        self.assertEqual(len(answer["yes"]), 6)
        self.assertEqual(answer["no"], [])
        self.request.update(known=[0, None, 0, 0], required=[])
        answer = resolve(self.grid, self.request)
        self.assertEqual(answer["minimum"], [[]])
        self.assertEqual(answer["yes"], [])
        self.assertEqual(len(answer["no"]), 2)

    def test_corruption(self):
        for change in (
            dict(known=[True] * 4),
            dict(known=[None]),
            dict(known=[0, 0, 0, 5]),
            dict(required=[0, 0]),
            dict(required=[3]),
            dict(grid="wrong"),
            dict(result={}),
        ):
            with self.assertRaises(ValueError):
                resolve(self.grid, dict(self.request, **change))

    def test_outside_selection(self):
        self.request.update(known=[None, None, 2, None], required=[0, 2])
        result = resolve(self.grid, self.request)
        self.assertEqual(len(result["no"]), 6)
        self.assertEqual(support(self.grid, self.request, result), dict(core=[0], witnesses=[1]))
        self.assertEqual(outside(self.grid, self.request, result), [0])
        for bad in [dict(outside=[]), dict(support=dict(core=[0], witnesses=[0]))]:
            with self.assertRaises(ValueError):
                resolve(self.grid, dict(self.request, **bad))

    def test_no_outside_when_all_required(self):
        self.request.update(required=[0, 1, 2])
        result = resolve(self.grid, self.request)
        self.assertEqual(outside(self.grid, self.request, result), [])
        self.grid.pop("probes")
        self.grid["plan"].pop("probes")
        self.assertEqual(outside(self.grid, self.request, result), [])

    def test_rule(self):
        from proof_atlas.rules import rule, source

        def read():
            return rule(self.grid, self.request, resolve(self.grid, self.request))

        self.assertEqual(read()["status"], "refuted")
        self.request.update(known=[None, None, None, 3], required=[1])
        self.assertEqual(read(), dict(status="open", omitted=[0, 2], witness=None))
        self.assertIn("atlasQuestion none", source(self.grid, self.request, read()))
        self.request.update(known=[0, 1, None, None], required=[0, 1, 2])
        self.assertEqual(read()["status"], "inherited")
        with self.assertRaises(ValueError):
            source(self.grid, self.request, read(), "by decide")
        with self.assertRaisesRegex(ValueError, "Saved rule"):
            resolve(self.grid, dict(self.request, rule=dict(status="open")))

    def test_rule_prefers_menu_counterexample(self):
        from proof_atlas.rules import rule

        self.request.update(known=[None, None, 2, None], required=[0, 2])
        data = rule(self.grid, self.request, resolve(self.grid, self.request))
        self.assertEqual(data, dict(status="refuted", omitted=[1], witness="AtlasPoint11"))
