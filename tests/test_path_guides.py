from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from proof_atlas.path_guides import checked
from proof_atlas.replay import canonical, sha


class PathGuide(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        text = b"Title\r\nAn estimate\r\non the interval\r\n"
        (self.root / "paper.tex").write_bytes(text)
        self.books = [dict(file="paper.tex", sha=sha(text))]
        step = dict(origin=1, target=3, route="value/fn")
        self.arg = dict(proposition=True, instance=False, binder="hp", expected="P")
        self.report = dict(
            witnesses=[dict(book=0, left=[], right=[step])],
            joint=dict(calls=[dict(step, result="Q", arguments=[self.arg])]),
        )
        self.entry = dict(
            witness=0,
            step=0,
            line=2,
            excerpt="An estimate\non the interval",
            binder="hp",
            expected="P",
            result="Q",
            question="Why?",
            answer="By P.",
            limit="Only here.",
        )
        self.guide = dict(report="scan", entries=[self.entry])

    def check(self):
        raw = canonical(self.guide)
        checked(
            dict(sha256="scan", guide=raw.decode(), guide_sha256=sha(raw)), self.report, self.books, self.root
        )

    def test_exact(self):
        self.check()

    def test_wrong_report(self):
        self.guide["report"] = "other"
        with self.assertRaises(ValueError):
            self.check()

    def test_changed_location(self):
        for key, value in dict(
            line=1, witness=False, step=-1, expected="P2", result="Q2", binder="other", excerpt="An estimate "
        ).items():
            with self.subTest(key=key):
                original = self.entry[key]
                self.entry[key] = value
                with self.assertRaises(ValueError):
                    self.check()
                self.entry[key] = original

    def test_ambiguous_premise(self):
        self.report["joint"]["calls"][0]["arguments"].append(self.arg)
        with self.assertRaises(ValueError):
            self.check()

    def test_instance(self):
        self.arg["instance"] = True
        with self.assertRaises(ValueError):
            self.check()

    def test_changed_source(self):
        (self.root / "paper.tex").write_text("New title\nAn estimate\non the interval\n")
        with self.assertRaises(ValueError):
            self.check()
