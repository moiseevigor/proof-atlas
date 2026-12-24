import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas import check, project, starter


class ReferenceContract(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name) / "edition"
        starter.init(self.root)
        config = self.root / "atlas.config.json"
        config.write_text(json.dumps(json.loads(config.read_bytes()) | {"references": True}))
        self.fact = dict(id="lemma", kind="source", work="paper", place="p. 1",
                         uses=[dict(book=0, claim=0, part="proof", line=1, quote="Example")])
        self.data = dict(works={"paper": dict(authors="A", title="Title", year=2020, venue="Lab")},
                         facts=[self.fact])

    def validate(self):
        (self.root / "references.json").write_text(json.dumps(self.data))
        return project.validate(self.root)

    def test_host_can_apply_its_own_policy(self):
        rows = self.validate()
        def screen(data, books, terms, need):
            self.assertEqual(data, self.data)
            need(False, "title", "host rejected the title")
        with self.assertRaisesRegex(ValueError, "host rejected"):
            check(rows, lambda key: (self.root / key).read_bytes(), reference_policy=screen)

    def test_invalid_claim_and_unsafe_url(self):
        self.fact["uses"][0]["claim"] = True
        with self.assertRaisesRegex(ValueError, "claim"):
            self.validate()
        self.data["works"]["paper"]["url"] = "javascript:alert(1)"
        with self.assertRaisesRegex(ValueError, "web address"):
            self.validate()

    def test_library_use_requires_a_real_declaration(self):
        self.fact.update(kind="library", title="Result", uses=[dict(term=0, names=["Result"])])
        self.validate()
        self.fact["uses"][0]["term"] = 1000000
        with self.assertRaisesRegex(ValueError, "term"):
            self.validate()
