import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from urllib.parse import parse_qs

from proof_atlas.citation_links import citation_link
from proof_atlas.starter import init


class CitationLinks(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "nearest"
        init(self.root, example="nearest")

    def test_exact_position(self):
        claim = citation_link(self.root, 0, 4)
        statement = citation_link(self.root, 0, 4, index=2)
        body = citation_link(self.root, 0, 4, index=2, route="value")
        nested = citation_link(self.root, 0, 4, index=2, route="type/body")
        links = [parse_qs(link[1:]) for link in (claim, statement, body, nested)]
        self.assertEqual(len({params["anchor"][0] for params in links}), 4)
        self.assertEqual(links[0]["mode"], ["article"])
        self.assertNotIn("route", links[0])
        self.assertEqual(links[1]["route"], ["type"])

    def test_reject_unlinked_or_unknown_positions(self):
        for book, claim, index, route in [
            (-1, 4, 2, "type"),
            (0, -1, 2, "type"),
            (0, 4, 3, "value"),
            (0, 0, 2, "type"),
            (0, 4, 2, "type/unknown"),
            (0, 4, None, "type"),
        ]:
            with self.subTest(claim=claim, index=index, route=route), self.assertRaises(ValueError):
                citation_link(self.root, book, claim, index=index, route=route)

    def test_changed_valid_index(self):
        before = citation_link(self.root, 0, 4, index=2)
        path = self.root / "atlas.json"
        path.write_text(json.dumps(json.loads(path.read_bytes()), indent=4))
        self.assertNotEqual(before, citation_link(self.root, 0, 4, index=2))

    def test_no_formalization(self):
        article = self.root.parent / "echo"
        init(article, example="echo")
        self.assertIn("mode=article&anchor=", citation_link(article, 0, 0))
        with self.assertRaises(ValueError):
            citation_link(article, 0, 0, index=0)
