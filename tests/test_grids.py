from copy import deepcopy
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from proof_atlas import grids, starter
from proof_atlas.project import validate


class GridTest(unittest.TestCase):
    def load(self, example):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        starter.init(root, example=example)
        validate(root, packets=True)
        self.terms = json.loads((root / "atlas.json").read_bytes())
        ev = json.loads((root / "atlas.config.json").read_bytes())["replayEvidence"]
        self.report = json.loads(ev["report"])
        self.grid = json.loads(ev["guide"])["grid"]

    def compare(self, expected):
        actual = [[cell["holds"] for cell in row["cells"]] for row in self.grid["results"]]
        self.assertEqual(expected, actual)

    def test_tags(self):
        self.load("tags")
        lists = [list(v) for n in range(3) for v in product([7, 8], repeat=n)]
        self.compare(
            [[len(set(x)) == len(x), set(x) <= set(y), len(x) <= len(y)] for x, y in product(lists, repeat=2)]
        )

    def test_samples(self):
        self.load("samples")
        self.compare(
            [
                [x == y, a <= 202, b[y] >= 204, a < b[x]]
                for x, y, a, b in product(
                    [0, 1],
                    [0, 1],
                    [202, 204, 205],
                    [(201, 204), (204, 201), (202, 202), (204, 204), (205, 205)],
                )
            ]
        )

    def test_reject(self):
        self.load("tags")
        for field, value in (("holds", 1), ("holds", False), ("proposition", "True")):
            data = deepcopy(self.grid)
            data["results"][0]["cells"][-1][field] = value
            with self.assertRaises(ValueError):
                grids.validate(self.terms, self.report, data)

    def test_invalid_axes(self):
        self.load("tags")
        for field, value in (
            ("choices", []),
            ("choices", [dict(label=str(i), lean=str(i)) for i in range(40)]),
            ("parameter", "unknown"),
        ):
            plan = deepcopy(self.grid["plan"])
            plan["axes"][0][field] = value
            with self.assertRaises(ValueError):
                grids.prepare(self.terms, self.report, plan)

    def test_probes(self):
        self.load("tags")
        self.assertEqual(len(self.grid["results"]), 49)
        self.assertEqual(len(self.grid["probes"]), 3)
        for values in ([0, 1], [0], [0, 9], [True, 1], [{"label": "x", "lean": "[]"}, 2]):
            plan = deepcopy(self.grid["plan"])
            plan["probes"][0]["values"] = values
            with self.assertRaises(ValueError):
                grids.prepare(self.terms, self.report, plan)
        self.grid["probes"][0]["cells"][-1]["holds"] = True
        with self.assertRaises(ValueError):
            grids.validate(self.terms, self.report, self.grid)
