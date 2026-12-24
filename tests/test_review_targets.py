"""Synthetic whole-link judgments under both storage formats."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from proof_atlas.review_targets import check_reviews
from proof_atlas.starter import init


class ReviewTargets(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        self.file = self.base / "export.json"

    def fixture(self, example):
        self.root = self.base / example
        init(self.root, example=example)
        config = json.loads((self.root / "atlas.config.json").read_bytes())
        book = json.loads((self.root / "books.json").read_bytes())[0]
        item = next(c for c in book["claims"] if c["ids"])
        term = json.loads((self.root / "atlas.json").read_bytes())[item["ids"][0]]
        prefix = "atlas-" + config["key"]
        plan = {}
        if example == "weighing-modules":
            plan["supportPlan"] = config["pins"]["annotations"]
            prefix += "-v2/" + plan["supportPlan"]
        else:
            prefix += "-v1"
        return dict(
            id="one",
            date="test",
            reviewer="Synthetic",
            reason="control",
            status="Disputed",
            key="/".join([prefix, book["sha"], item["id"], term["sha"]]),
            name=term["name"],
            article=book["file"],
            claim=item["id"],
            moduleHash=term["hash"],
            packetHash=term["sha"],
            path=term["path"],
            source=term["source"],
            line=term["at"],
            excerpt=term["quote"],
            termScope=term["scope"],
            claimScope=item.get("scope", ""),
            inspectedPath="type",
            **plan,
        )

    def check(self, notes):
        self.file.write_text(json.dumps(notes))
        return check_reviews(self.root, [self.file])

    def test_support(self):
        note = self.fixture("weighing-modules")
        self.assertEqual(self.check([note])["support_plan"], note["supportPlan"])
        for field in ("key", "supportPlan", "excerpt", "packetHash", "claimScope", "inspectedPath", "status"):
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.check([dict(note, **{field: "wrong"})])
        del note["supportPlan"]
        with self.assertRaises(ValueError):
            self.check([note])

    def test_legacy_and_invalid(self):
        note = self.fixture("replay")
        self.assertEqual(self.check([note])["targets"], {"correspondence": 1})
        for invalid in (
            [],
            {},
            [note, note],
            [dict(note, clause="unknown")],
            [dict(note, supportPlan="wrong")],
        ):
            with self.assertRaises(ValueError):
                self.check(invalid)
