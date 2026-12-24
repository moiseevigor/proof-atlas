from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from proof_atlas import counterexamples, starter
from proof_atlas.project import validate


class FailureTest(unittest.TestCase):
    def load(self, example):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        starter.init(root, example=example)
        validate(root, packets=True)
        self.terms = json.loads((root / "atlas.json").read_bytes())
        ev = json.loads((root / "atlas.config.json").read_bytes())["replayEvidence"]
        self.report = json.loads(ev["report"])
        self.data = json.loads(ev["guide"])["counterexamples"]

    def test_records(self):
        for example, keys in [
            ("tags", ["distinct", "registered"]),
            ("samples", ["matched", "early", "late"]),
        ]:
            self.load(example)
            self.assertEqual([c["drop"] for c in self.data["cases"]], keys)
            for row, case in zip(self.data["results"], self.data["cases"], strict=True):
                inputs = self.report["results"][row["index"]]["inputs"]
                self.assertEqual(next(x["name"] for x in inputs if x["route"] == row["route"]), case["drop"])
                self.assertEqual(row["type"].count("¬"), 2)

    def test_selection(self):
        self.load("tags")
        for change in (dict(drop="observed"), dict(values={"observed": "[]"}), dict(target="other")):
            with self.assertRaises(ValueError):
                counterexamples.prepare(self.terms, self.report, [dict(self.data["cases"][0], **change)])

    def test_archive_changes(self):
        self.load("tags")
        for section, key, value in [
            ("cases", "drop", "other"),
            ("cases", "values", dict(observed="[]", registry="[]")),
            ("results", "route", "type/domain"),
            ("results", "type", "True"),
            ("results", "axioms", ["sorryAx"]),
        ]:
            data = deepcopy(self.data)
            data[section][0][key] = value
            with self.assertRaises(ValueError):
                counterexamples.validate(self.terms, self.report, data)

    def test_bounded_counts(self):
        from itertools import product

        lists = [list(v) for n in range(4) for v in product(range(2), repeat=n)]
        for observed, registry in product(lists, repeat=2):
            distinct = len(set(observed)) == len(observed)
            registered = set(observed) <= set(registry)
            if distinct and registered:
                self.assertLessEqual(len(observed), len(registry))
