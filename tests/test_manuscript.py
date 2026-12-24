import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas import manuscript, project, starter


class ManuscriptTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.out = self.root / "atlas"
        self.plan = self.root / "plan.json"
        self.file = self.root / "article.tex"
        self.file.write_bytes("α < β & γ\r\nOne\r\nTwo\r\nOne\r\nEnd".encode())
        self.paper = dict(
            name="Experiment",
            key="experiment",
            file=self.file.name,
            sha256=hashlib.sha256(self.file.read_bytes()).hexdigest(),
            question="What changed?",
            lead="Source study",
            groups=[[0, "Inputs", "Observations"]],
            statements=[
                dict(
                    id=str(n),
                    kind="observation",
                    title="Observation",
                    text="Reading",
                    number=str(n),
                    excerpt=q,
                )
                for n, q in enumerate(["α < β & γ", "One\nTwo", "One", "End"])
            ],
        )
        self.paper["statements"][2]["at"] = 4
        self.plan.write_text(json.dumps(self.paper))

    def test_unchanged_conclusion_inherits_review(self):
        statements = self.paper["statements"]
        statements[0]["rests_on"] = ["1"]
        statements[1]["rests_on"] = ["3", "0"]
        self.plan.write_text(json.dumps(self.paper))
        manuscript.annotate(self.file, self.plan, self.out)
        self.file.write_bytes(self.file.read_bytes().replace(b"End", b"New assumption"))
        results = manuscript.compare(self.out, self.file)["excerpts"]
        self.assertEqual(results[0]["status"], "same-line")
        self.assertEqual(results[0]["review_paths"], [["0", "1", "3"]])
        self.assertEqual(results[1]["review_paths"], [["1", "3"]])
        self.assertEqual(results[3]["review_paths"], [])

    def test_edited_dependency_index(self):
        self.paper["statements"][1]["rests_on"] = ["0"]
        self.plan.write_text(json.dumps(self.paper))
        manuscript.annotate(self.file, self.plan, self.out)
        index = self.out / "books.json"
        data = json.loads(index.read_bytes())
        data[0]["claims"][1]["cites"] = {}
        index.write_text(json.dumps(data))
        with self.assertRaisesRegex(ValueError, "Changed manuscript annotation"):
            project.validate(self.out)

    def test_exact_source(self):
        manuscript.annotate(self.file, self.plan, self.out)
        self.assertEqual(self.file.read_bytes(), (self.out / self.file.name).read_bytes())
        claims = json.loads((self.out / "books.json").read_bytes())[0]["claims"]
        self.assertEqual([(c["line"], c["end"]) for c in claims], [(1, 1), (2, 3), (4, 4), (5, 5)])
        self.assertIn("α &lt; β &amp; γ", (self.out / "read/0-0.html").read_text())
        self.assertFalse((self.out / "terms").exists())

    def test_compare_does_not_transfer(self):
        manuscript.annotate(self.file, self.plan, self.out)
        before = project.validate(self.out)
        self.file.write_text("α < β & γ\nChanged\nOne\nTwo\nOne\nRevised")
        report = manuscript.compare(self.out, self.file)
        self.assertEqual(
            [x["status"] for x in report["excerpts"]], ["same-line", "moved", "ambiguous", "missing"]
        )
        self.assertEqual(report["excerpts"][1]["candidate"], 3)
        self.assertNotEqual(report["original"], report["candidate"])
        self.assertEqual(before, project.validate(self.out))
        with self.assertRaisesRegex(ValueError, "edition changed"):
            manuscript.annotate(self.file, self.plan, self.root / "another")

    def test_ambiguous_line_and_boundaries(self):
        src = manuscript.Manuscript(b"x\nxx\nyyy\n")
        self.assertEqual(src.locate("\nxx", 1), (1, 2))
        self.assertEqual(src.locate("x", 1), (1, 1))
        for excerpt, line in [
            ("x", None),
            ("x", 2),
            ("yy", 3),
            ("xx", 1),
            ("x", True),
            ("x", 0),
            ("x", 5),
            ("", 2),
        ]:
            with self.assertRaises(ValueError):
                src.locate(excerpt, line)

    def test_rehashed_annotation(self):
        manuscript.annotate(self.file, self.plan, self.out)
        file = self.out / "annotations.json"
        plan = json.loads(file.read_bytes())
        plan["statements"][2]["at"] = 2
        file.write_text(json.dumps(plan))
        config = self.out / "atlas.config.json"
        conf = json.loads(config.read_bytes())
        conf["pins"]["annotations"] = hashlib.sha256(file.read_bytes()).hexdigest()
        config.write_text(json.dumps(conf))
        with self.assertRaisesRegex(ValueError, "Changed manuscript annotation"):
            project.validate(self.out)

    def test_no_implicit_compilation(self):
        base = Path(__file__).resolve().parents[1] / "examples"
        with self.assertRaisesRegex(ValueError, "--compile"):
            manuscript.annotate(base / "probe.tex", base / "probe.json", self.out)
        self.assertFalse(self.out.exists())

    def test_old_edition_wrong_quote_or_line(self):
        starter.init(self.out)
        path = self.out / "atlas.json"
        original = json.loads(path.read_bytes())
        for change in [dict(at=1), dict(at=None), dict(quote="edited"), dict(source="../bogus.tex")]:
            path.write_text(json.dumps([original[0] | change]))
            with self.assertRaisesRegex(ValueError, "warming"):
                project.validate(self.out)
