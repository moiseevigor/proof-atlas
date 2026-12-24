from pathlib import Path
import tempfile
import json
from unittest import TestCase

from proof_atlas import starter
from proof_atlas.call_types import selected, argument_paths
from proof_atlas.reading_guides import check_applications


class ApplicationTest(TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "article"
        starter.init(self.root, example="weighing-modules")
        self.books = json.loads((self.root / "books.json").read_bytes())
        self.terms = json.loads((self.root / "atlas.json").read_bytes())
        self.note = json.loads(
            (Path(__file__).resolve().parents[1] / "examples/guides/applications/weighing.json").read_bytes()
        )["applications"][0]
        (step,) = selected(self.root, self.terms)[4]
        self.paths = list(argument_paths(step["route"]))
        rows = [{} for _ in self.terms]
        rows[4]["call_types"] = [dict(**step, arguments=[dict(path=self.paths[-1], expected="0 ≤ 3 / 25")])]
        rows[3]["inputs"] = [
            dict(
                route="type" + "/body" * 6 + "/domain",
                name="hd",
                branch="",
                proposition=True,
                instance=False,
                display="0 ≤ d",
            )
        ]
        self.report = dict(call_checker_sha256="fixture", results=rows)

    def verify(self, notes):
        check_applications(notes, self.root, self.books, self.terms, self.report)

    def test_application(self):
        self.verify([self.note])
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            self.verify([self.note, self.note])
        for key, value in [
            ("quote", "0.120 g"),
            ("argument", self.paths[-2]),
            ("expected", "0 ≤ 1 / 4"),
            ("cited", "possibleChange"),
            ("caller", "symmetricLoss"),
        ]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.verify([{**self.note, key: value}])

    def test_input_role(self):
        self.report["results"][3]["inputs"][0]["proposition"] = False
        with self.assertRaisesRegex(ValueError, "applied hypothesis"):
            self.verify([self.note])
        self.report.pop("call_checker_sha256")
        with self.assertRaisesRegex(ValueError, "call type"):
            self.verify([self.note])

    def test_bundled_article(self):
        article = self.root.parent / "applied"
        starter.init(article, example="weighing-applied")
        evidence = json.loads((article / "atlas.config.json").read_bytes())["replayEvidence"]
        self.assertEqual(json.loads(evidence["guide"])["applications"], [self.note])
        report = json.loads(evidence["report"])
        call, = report["results"][4]["call_types"]
        self.assertEqual(call["arguments"][-1]["expected"], self.note["expected"])
