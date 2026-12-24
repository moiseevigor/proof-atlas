from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from proof_atlas import run_archive, starter
from proof_atlas.project import validate


class LogTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        starter.init(self.root, example="logged")
        validate(self.root, packets=True)
        self.guide = json.loads(
            json.loads((self.root / "atlas.config.json").read_bytes())["replayEvidence"]["guide"]
        )
        self.item = self.guide["recorded"]
        self.measurement = self.guide["measurement"]

    def test_attachment(self):
        output = run_archive.check(self.root, None, False, None, "lean", None, None)
        self.assertFalse(output["compiled"])
        self.assertEqual(output["csv_sha256"], self.item["csv_sha256"])
        self.assertEqual(output["result"]["A"]["conflict"], [2, 0])
        self.assertEqual(output["result"]["B"]["conflict"], [0, 2])

    def test_minimum_sets(self):
        from itertools import combinations, product
        from proof_atlas.recorded_run import sensitivity

        for rs in product(range(-2, 3), repeat=4):
            for c, e in product(range(3), repeat=2):
                allowed = range(-c, c + 1)
                for k in range(5):
                    feasible = {}
                    for lines in combinations(range(2, 6), k):
                        for u in allowed:
                            if all(i in lines or abs(r - u) <= e for i, r in enumerate(rs, 2)):
                                feasible[lines] = u
                                break
                    if feasible:
                        break
                found = sensitivity(rs, c, e)
                self.assertEqual(found["minimum"], k)
                self.assertEqual({tuple(x["lines"]): x["offset"] for x in found["options"]}, feasible)

    def test_log_minimum(self):
        for item in self.item["sensitivity"].values():
            self.assertEqual(item["minimum"], 1)
            self.assertEqual(item["options"], [dict(lines=[4], offset=0)])
        self.item["sensitivity"]["A"]["minimum"] = 0
        with self.assertRaises(ValueError):
            run_archive.validate(self.guide)

    def test_intervals(self):
        for model, last in [("A", -1), ("B", 2)]:
            windows = self.item["sensitivity"][model]["windows"]
            self.assertEqual(windows, [[2, 0, 0], [3, 0, 0], [4, last, last]])
            windows[0][0] = 3
            with self.assertRaises(ValueError):
                run_archive.validate(self.guide)
            windows[0][0] = 2

    def test_zero_offset_and_repeated_labels(self):
        req = run_archive.parse(self.measurement, run_archive.HEADER + "\n0,204,0,1\n0,202,0,1\n")
        for model in run_archive.omissions(self.measurement, req).values():
            self.assertEqual(model["windows"], [[2, -1, 1], [3, -3, -1]])

    def test_csv(self):
        text = run_archive.HEADER + "\n0,-3,2,1\n0,-4,2,1\n"
        self.assertEqual(run_archive.parse(self.measurement, text)["readings"], [[0, -3], [0, -4]])
        for bad in [
            text[:-1],
            text.replace("\n", "\r\n"),
            text.replace("-4", "-0"),
            text.replace("-3", "03"),
            text.replace("-3", "-3,0"),
            text.replace("reading", "value"),
            text.replace("-4,2", "-4,3"),
        ]:
            with self.assertRaises(ValueError):
                run_archive.parse(self.measurement, bad)

    def test_corruption(self):
        for key in ["source", "digest", "sha256", "csv_sha256"]:
            guide = deepcopy(self.guide)
            guide["recorded"][key] += "z"
            with self.assertRaises(ValueError):
                run_archive.validate(guide)
        self.item["csv"] = self.item["csv"].replace("203", "204")
        with self.assertRaises(ValueError):
            run_archive.validate(self.guide)

    def test_replay_claims(self):
        claims = deepcopy(self.item["claims"])
        claims[-1]["type"] = "True"
        with patch(
            "proof_atlas.bridges.run_comparison",
            return_value=dict(original=self.measurement["claims"], design=claims),
        ):
            with self.assertRaisesRegex(ValueError, "Replayed readings"):
                run_archive.check(self.root, None, True, None, "lean", None, None)
