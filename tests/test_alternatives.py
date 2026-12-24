from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas import alternatives, starter
from proof_atlas.project import validate


class AlternativesTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        starter.init(self.root, example="tags")
        self.terms = json.loads((self.root / "atlas.json").read_bytes())
        ev = json.loads((self.root / "atlas.config.json").read_bytes())["replayEvidence"]
        self.report = json.loads(ev["report"])
        self.data = json.loads(ev["guide"])["alternative"]

    def test_exact_record(self):
        validate(self.root, packets=True)
        (row,) = self.data["results"]
        self.assertEqual(row["target"], "tagCapacity")
        self.assertEqual(row["before"], ["Classical.choice", "Quot.sound", "propext"])
        self.assertEqual(row["after"], ["propext"])
        self.assertIn("observed.Nodup", row["statement"])
        self.assertIn("observed ⊆ registry", row["statement"])

    def test_tampering(self):
        for key, value in [
            ("route", "value"),
            ("after", []),
            ("statement", "True"),
            ("before", []),
            ("target", "other"),
        ]:
            altered = deepcopy(self.data)
            altered["results"][0][key] = value
            with self.assertRaises(ValueError):
                alternatives.validate(self.root, self.terms, self.report, altered)

    def test_strict_reduction(self):
        for after in [["sorryAx"], ["propext", "other"], ["propext", "Quot.sound", "Classical.choice"]]:
            altered = deepcopy(self.data)
            altered["results"][0]["after"] = after
            with self.assertRaisesRegex(ValueError, "strict reduction"):
                alternatives.validate(self.root, self.terms, self.report, altered)

    def test_missing_reference(self):
        self.data["plan"]["original"] = "List.mem_cons"
        with self.assertRaisesRegex(ValueError, "direct proof"):
            alternatives.validate(self.root, self.terms, self.report, self.data)
