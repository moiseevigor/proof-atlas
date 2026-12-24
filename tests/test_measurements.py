from copy import deepcopy
import json
from zipfile import ZipFile
from pathlib import Path
import unittest

from proof_atlas import measurements


class MeasurementTests(unittest.TestCase):
    def setUp(self):
        with ZipFile(Path(measurements.__file__).with_name("models.zip")) as archive:
            config = json.loads(archive.read("atlas.config.json"))
            self.terms = json.loads(archive.read("atlas.json"))
        self.guide = json.loads(config["replayEvidence"]["guide"])
        self.record = self.guide["measurement"]
        self.plan = self.record["plan"]

    def test_measurement(self):
        measurements.validate(self.guide, self.terms)
        self.assertIn("i = 2 ∧ 2 * e < 3", self.record["claims"][4]["type"])
        self.assertEqual(self.record["answers"], [a["digest"] for a in self.guide["answers"]])

    def test_changes(self):
        for change in (
            dict(answers=[0, 0]),
            dict(answers=[1, 0]),
            dict(early_ceiling=204),
            dict(observed=[[0, 204], [0, 204]]),
            dict(differences=[[1, 204, 201]]),
            dict(differences=[[2, 204, 204]]),
            dict(observed=[[True, 204]]),
        ):
            guide = deepcopy(self.guide)
            guide["measurement"]["plan"].update(change)
            with self.assertRaises(ValueError):
                measurements.validate(guide, self.terms)

    def test_different_queries(self):
        self.guide["answers"][1]["selection"]["required"] = []
        with self.assertRaisesRegex(ValueError, "Hold all assumptions"):
            measurements.predictions(self.guide, self.plan)

    def test_corruption(self):
        self.record["claims"][0]["type"] = "True"
        with self.assertRaises(ValueError):
            measurements.validate(self.guide, self.terms)

    def test_offset_certificates(self):
        names = [c["name"] for c in self.record["claims"]]
        self.assertEqual(names[-4:], ["SharedOffset.overlap", "SharedOffset.pairTest", "gapBounds", "allDesigns"])
        self.assertIn("3 ≤ 4 * e", self.record["claims"][-1]["type"])
        self.plan["shared_offset"] = 1
        with self.assertRaisesRegex(ValueError, "boolean"):
            measurements.source(self.guide, self.plan, "Samples")

    def test_previous_measurement(self):
        self.plan.pop("shared_offset")
        script, names = measurements.source(self.guide, self.plan, "Samples")
        self.assertNotIn("SharedOffset", script)
        self.assertEqual(len(names), 6)
