from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from proof_atlas.citation_links import citation_link
from proof_atlas.citation_review import Index, compare, compare_link, first_change, position, scope_change
from proof_atlas.starter import init


class CitationReview(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.old = self.root / "old"
        self.new = self.root / "new"
        init(self.old, example="weighing")
        init(self.new, example="weighing-modules")
        self.url = citation_link(self.old, 0, 4, index=4, route="type/body")

    def test_same_statement_changed_proof(self):
        report = compare_link(
            self.old, self.new, "https://example.invalid/" + self.url, site=self.root / "site"
        )
        self.assertEqual(report["changed"], ["lean_sources", "module", "object", "packet"])
        diff = report["differences"]
        for key in ("type", "selected", "binders"):
            self.assertIsNone(diff[key])
        self.assertEqual(
            diff["value"]["labels"], ["Constant · dryingLoss._proof_1_3", "Constant · widthLimit"]
        )
        self.assertEqual(
            diff["value"]["after"], citation_link(self.new, 0, 4, index=4, route=diff["value"]["route"])
        )
        self.assertTrue((self.root / "site" / "after" / "citation-links.js").exists())

    def test_original_first(self):
        for url in (self.url + "&claim=4", self.url.replace("claim=4", "claim=3"), self.url + "a", "#book=0"):
            with self.assertRaises(ValueError):
                compare_link(self.old, self.new, url, site=self.root / "site")
            self.assertFalse((self.root / "site").exists())
        with self.assertRaises(ValueError):
            compare_link(self.new, self.old, self.url)

    def test_no_guessing(self):
        a, b = Index(self.old), Index(self.new)
        c = b.books[0]["claims"][4]
        c["ids"] = []
        self.assertEqual(compare(a, b, self.url)["status"], "missing declaration")
        b.books[0]["claims"].append(c)
        self.assertEqual(compare(a, b, self.url)["status"], "ambiguous claim")
        b.books[0]["claims"] = b.books[0]["claims"][:4]
        self.assertEqual(compare(a, b, self.url)["status"], "missing claim")

    def test_changed_scope(self):
        def packet(name):
            return dict(
                type=2,
                kind=[4, 0, 7],
                children=[[], [], [0, 1]],
                payloads=[{"name": name}, {"index": 0}, {"binderName": "x"}],
            )

        a, b = packet("Nat"), packet("Int")
        x, left = position(a, "type/body")
        y, right = position(b, "type/body")
        self.assertIsNone(first_change(a, b, x, y, "type/body"))
        self.assertEqual(scope_change(a, b, left, right), "type/domain")
        self.assertIsNone(position(a, "type/body/arg"))

    def test_shared_nodes(self):
        # One node in the original can map to two different nodes in the revision.
        a = dict(kind=[4, 5], children=[[], [0, 0]], payloads=[{"name": "a"}, {}])
        b = dict(kind=[4, 4, 5], children=[[], [], [0, 1]], payloads=[{"name": "a"}, {"name": "b"}, {}])
        self.assertEqual(first_change(a, b, 1, 2, "type"), "type/arg")

    def test_article_only(self):
        echo = self.root / "echo"
        init(echo, example="echo")
        report = compare_link(echo, echo, citation_link(echo, 0, 1))
        self.assertEqual(report["status"], "claim candidate")
        self.assertEqual(report["changed"], [])
        self.assertNotIn("differences", report)

    def test_relocated_report(self):
        echo = self.root / "echo"
        init(echo, example="echo")
        moved = self.root / "revised"
        relocate(echo, moved, self.root)
        report = compare_link(echo, moved, citation_link(echo, 0, 1))
        self.assertEqual(report["after"]["key"], "listener")
        self.assertEqual(report["after"]["claim"], 2)
        self.assertEqual(report["after"]["lines"], [9, 9])
        self.assertEqual(report["after"]["excerpt"], report["before"]["excerpt"])
        self.assertEqual(report["after"]["link"], citation_link(moved, 0, 2))


def relocate(echo, moved, folder):
    """Swap two independent reporting steps and their manuscript positions."""
    import hashlib
    import json
    from proof_atlas.manuscript import annotate

    doc = json.loads((echo / "annotations.json").read_bytes())
    original = (echo / "original/echo.md").read_text()
    steps = doc["statements"]
    listener, model = steps[1:3]
    text = original.replace(
        listener["excerpt"] + "\n\n" + model["excerpt"], model["excerpt"] + "\n\n" + listener["excerpt"]
    )
    steps[1:3] = [model, listener]
    for i, step in enumerate(steps, 1):
        step.pop("at")
        step.pop("end")
        step["number"] = str(i)
    source = folder / "echo.md"
    source.write_text(text)
    doc["sha256"] = hashlib.sha256(source.read_bytes()).hexdigest()
    plan = folder / "moved.json"
    plan.write_text(json.dumps(doc))
    annotate(source, plan, moved)
