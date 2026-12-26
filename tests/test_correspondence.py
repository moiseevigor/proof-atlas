import contextlib
import gzip
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from proof_atlas import cli, correspondence as co, project, review_pdf, starter


class Correspondence(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "paper.tex").write_text("one\ntwo\nthree\n")
        (self.root / "terms").mkdir()
        self.packet = dict(type=1, kind=["const", "app", "const"], children=[[], [0, 0], []],
                           payloads=["A", None, "proof"])
        with gzip.open(self.root / "terms/0.gz", "wt") as f:
            json.dump(self.packet, f)
        pin = co.type_hash(self.packet)
        self.book = dict(file="paper.tex", sha="art", edition="v1", claims=[])
        for i, key in enumerate(["one", "two", "three"]):
            x = dict(id=key, line=i+1, end=i+1, ids=[], correspondences=[], cites={str((i+1)%3): 1})
            self.book["claims"].append(x)
            if i == 2:
                break
            edge = dict(term=0, label=key, name="T", typeHash=pin, scopeTypeHash=pin, title=key,
                        relation=["statement", "ingredient"][i], scope=key)
            if not i:
                edge.update(first=1, last=1, quote=key, assumptions=["continuous"])
            edge["fingerprint"] = co.fingerprint(edge)
            x.update(ids=[0], correspondences=[edge])
        self.first, self.second, self.last = self.book["claims"]
        self.edge = self.first["correspondences"][0]
        self.second.update(target=dict(relation="statement", priority=1, note="endpoints"))

    def check(self):
        co.validate(self.root, [self.book], [{"name":"T"}])

    def test_strongest_reverse_and_cyclic_dependencies(self):
        self.check()
        report = co.report(self.book)
        self.assertEqual(report["theorems"]["T"], ["one", "two"])
        self.assertEqual(report["statements"]["one"]["gaps"], ["three", "two"])
        self.assertTrue(report["statements"]["two"]["unmet"])
        self.assertEqual([report["totals"][k] for k in ("statement", "ingredient", "none", "conditional",
                          "conditionsUnknown", "missingRange", "frontier")], [1]*7)
        self.first["clauses"] = {"i":[1,1], "ii":[1,1]}
        self.edge["clauses"] = ["i"]
        new = co.report(self.book)
        self.assertEqual(new["statements"]["one"]["clauses"], {"i":"statement", "ii":"none"})
        self.assertEqual(co.changes(report, new), {"one":["statement", "part"]})

    def test_change_type_or_proof(self):
        pin = co.type_hash(self.packet)
        self.packet["payloads"][2] = "different proof"
        self.assertEqual(pin, co.type_hash(self.packet))
        self.packet["payloads"][0] = "B"
        self.assertNotEqual(pin, co.type_hash(self.packet))
        self.edge["scopeTypeHash"] = co.type_hash(self.packet)
        self.assertEqual(co.report(self.book)["totals"]["typeChanged"], 1)
        self.assertEqual(co.strongest([self.edge]), "none")
        self.edge.pop("scopeTypeHash")
        self.assertEqual(co.report(self.book)["totals"]["unpinned"], 1)

    def test_review_bound_to_edition_and_exact_link(self):
        r = self.edge
        r["review"] = dict(edition="v1", fingerprint=r["fingerprint"], reviewer="Reader",
                           date="2026-01-01", verdict="dispute")
        self.check()
        self.assertEqual(co.checked_review(r, "v1"), "dispute")
        self.assertEqual(co.checked_review(r, "v2"), "stale")
        r["scope"] = "revised"
        self.assertEqual(co.checked_review(r, "v1"), "stale")
        with self.assertRaisesRegex(ValueError, "fingerprint"):
            self.check()

    def test_reject_forged_records_and_totals(self):
        for k, v in [("quote","two"), ("typeHash","x"), ("last",2), ("clauses",["x"]),
                     ("alternatives",["one"]), ("assumptions","none")]:
            with self.subTest(k=k), patch.dict(self.edge, {k:v}):
                self.edge["fingerprint"] = co.fingerprint(self.edge)
                with self.assertRaises(ValueError):
                    self.check()
        self.book["coverage"] = {"statement":3}
        with self.assertRaisesRegex(ValueError, "totals"):
            self.check()

    def test_failed_build_diagnostic(self):
        err = io.StringIO()
        with patch("sys.argv", ["proof-atlas", "review-pdf", str(self.root), "output"]), \
                contextlib.redirect_stderr(err), self.assertRaises(SystemExit):
            cli.main()
        self.assertIn("atlas build", err.getvalue())

    def test_stale_pdf_after_scope_edit(self):
        data = self.root / "data"
        starter.init(data)
        def pdf(source, output):
            output.write_bytes(b"%PDF-1.5 test")
            return {}
        with patch.object(review_pdf, "typeset", pdf):
            made = review_pdf.write(data, self.root / "review")
            review_pdf.add(data, made)
            project.validate(data)
            path = data / "atlas.json"
            terms = json.loads(path.read_bytes())
            terms[0]["scope"] += " revised"
            path.write_text(json.dumps(terms))
            with self.assertRaisesRegex(ValueError, "Stale"):
                project.validate(data)
            with self.assertRaisesRegex(ValueError, "Stale"):
                review_pdf.add(data, made)
            with patch("sys.argv", ["proof-atlas","review-pdf",str(data),str(self.root / "new"),"--add"]):
                with contextlib.redirect_stdout(io.StringIO()):
                    cli.main()
            project.validate(data)

    def test_latex_failure_retains_source_and_link(self):
        source = "% Atlas link lemma -> Foo\nbroken"
        with patch("shutil.which", return_value="tectonic"), patch("subprocess.run") as run:
            run.return_value.returncode = 1
            run.return_value.stdout = "error: review.tex:2: bad input"
            with self.assertRaisesRegex(ValueError, "lemma -> Foo"):
                review_pdf.typeset(source, self.root / "failed.pdf")
        self.assertEqual((self.root / "failed.tex").read_text(), source)
