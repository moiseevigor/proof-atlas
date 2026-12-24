import copy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from proof_atlas import bounds, starter
from proof_atlas.citations import audit


class NearestTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "project"
        starter.init(self.root, example="nearest")
        self.spec = json.loads((self.root / "bounds.json").read_bytes())
        self.terms = json.loads((self.root / "atlas.json").read_bytes())
        self.book = json.loads((self.root / "books.json").read_bytes())[0]

    def test_one_shared_proof(self):
        self.assertEqual(self.terms[0]["name"], "reportingRule")
        self.assertEqual(audit(self.root)["counts"], {"direct": 4, "unlinked": 8})
        for i, t in enumerate(self.terms[1:], 1):
            self.assertEqual(t["dep"], "reportingRule")
            self.assertEqual(t["links"]["value"], {"0": t["path"][5:]})
            source = (self.root / f"lean/Interval{i}.lean").read_text()
            self.assertIn('Printed.reported "0.5"', source)
            self.assertIn("import Interval0", source)
            self.assertNotIn("def band ", source)

    def test_disconnected(self):
        for i in range(1, 5):
            terms = copy.deepcopy(self.terms)
            terms[i]["links"]["value"].clear()
            with self.assertRaisesRegex(ValueError, "citation"):
                bounds.check_edition(self.root, self.spec, terms, self.book)
        del self.book["claims"][3]["cites"]["2"]
        with self.assertRaisesRegex(ValueError, "citation"):
            bounds.check_edition(self.root, self.spec, self.terms, self.book)

    def test_mixed_models(self):
        self.spec["tests"][1].pop("decode")
        with self.assertRaisesRegex(ValueError, "decode"):
            bounds.generate(self.spec)
