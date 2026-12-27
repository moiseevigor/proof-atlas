import hashlib
import json
from pathlib import Path
import re
import shutil
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from proof_atlas import cli, project, review_pdf, starter

LEAN = """namespace Demo
structure Pair where
  low : Nat
  high : Nat
def Pair.width (p : Pair) : Nat := p.high - p.low
def Pair.Fits (p : Pair) (m : Nat) : Prop := p.width ≤ m
variable (p : Pair)
theorem fits {m n : Nat} (h : p.Fits m) (hmn : m ≤ n) :
    let w := p.width
    let bound_that_is_long_enough_to_break_the_line := n + 0
    w ≤ bound_that_is_long_enough_to_break_the_line ∧ (w ≤ n ∨ n ≤ w) ∧ ∃ k : Nat, w + k = n := by
  sorry
end Demo
"""


def printed(source):
    """The code lines of the sheet, as text."""
    out = []
    for pad, body in re.findall(r"\\codeline\{[^}]*\}\{(\d+)\}\{(.*?)\}(?=\\codeline|\}\\|\}\n|\}$)", source):
        body = re.sub(r"\\ldef\{[^}]*\}", "", re.sub(r"\\lsp\{\d\}", " ", body.replace(r"\lbr ", "")))
        out.append((int(pad), re.sub(r"\\l[a-z]+(?=\{)|[{}]", "", body.replace(r"\_", "_").replace(r"\{", "(").replace(r"\}", ")"))))
    return out


class ReviewCopy(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.data = self.root / "atlas"
        starter.init(self.data)

    def lean(self):
        """The same edition, whose result now has a longer statement and definitions."""
        terms = json.loads((self.data / "atlas.json").read_bytes())
        terms[0].update(module="Demo", name="Demo.fits", line=8)
        (self.data / "lean/Demo.lean").write_text(LEAN)
        (self.data / "atlas.json").write_text(json.dumps(terms))

    def test_article_and_columns(self):
        source, counts = review_pdf.latex(self.data)
        article = (self.data / "temperature.tex").read_text()
        marked = re.sub(r"(\\marktarget\{\d+\})*\\leanmark\{\d+\}\{[^}]*\}", "", source)
        for line in filter(None, article.split("\n")):
            self.assertIn(line, marked)
        self.assertEqual((counts["statements"], counts["results"]), (2, 1))
        self.assertIn(r"\hypertarget{claim1}{}", source)
        # the mark in the article and the number beside the Lean result lead to each other
        self.assertIn(r"\marktarget{1}\leanmark{1}{1}", source)
        self.assertIn(r"\leanhead{1}{Did the sample warm?}{mark1}", source)
        self.assertEqual(source.count("The formal model uses integer tenths"), 1)
        self.assertNotIn("Every Lean statement here was compiled", source)

    def test_lean_layout_and_links(self):
        self.lean()
        source, counts = review_pdf.latex(self.data)
        lines = printed(source)
        text = [line for _, line in lines]
        # A line end closes a `let`, so each keeps its own line, and the conclusion breaks at the outer ∧ alone.
        at = next(i for i, line in enumerate(text) if line.startswith("let w"))
        self.assertEqual(text[at], "let w := p.width")
        self.assertTrue(text[at + 1].endswith(":= n + 0"))
        self.assertIn("(w ≤ n ∨ n ≤ w) ∧", text)
        for label in ("context", "given", "assume", "shows"):
            self.assertIn(rf"\codeline{{{label}}}", source)
        links = set(re.findall(r"\\ldef\{([^}]*)\}", source))
        self.assertEqual(links, {"Demo.lean:2", "Demo.lean:5", "Demo.lean:6"})
        self.assertEqual(links, set(re.findall(r"\\defhead\{([^}]*)\}", source)))
        self.assertEqual(counts["definitions"], 3)

    def test_each_result_at_one_clause_has_its_own_link(self):
        terms = json.loads((self.data / "atlas.json").read_bytes())
        terms.append(dict(terms[0], title="Second result"))
        (self.data / "atlas.json").write_text(json.dumps(terms))
        books = json.loads((self.data / "books.json").read_bytes())
        books[0]["claims"][1]["ids"].append(1)
        (self.data / "books.json").write_text(json.dumps(books))
        source, counts = review_pdf.latex(self.data)
        self.assertEqual(counts["marks"], 2)
        for number in (1, 2):
            self.assertIn(rf"\leanmark{{{number}}}{{{number}}}", source)
            self.assertEqual(source.count(rf"\marktarget{{{number}}}"), 1)
            self.assertIn(rf"{{mark{number}}}", source)

    def test_opening_passage_keeps_its_result_before_the_first_statement(self):
        article = self.data / "temperature.tex"
        article.write_text("An introductory estimate.\n" + article.read_text())
        books = json.loads((self.data / "books.json").read_bytes())
        for claim in books[0]["claims"]:
            claim["line"] += 1
            claim["end"] += 1
        books[0]["passages"] = [dict(id="intro", line=1, end=1, ids=[0], scope="")]
        (self.data / "books.json").write_text(json.dumps(books))
        terms = json.loads((self.data / "atlas.json").read_bytes())
        terms[0]["at"] = 1
        (self.data / "atlas.json").write_text(json.dumps(terms))
        source, _ = review_pdf.latex(self.data)
        self.assertIn(r"\howto", source)
        self.assertIn(r"\leanmark{1}{1}", source)
        self.assertIn(r"\leanagain{1}", source)
        self.assertEqual(source.count(r"\leanhead{1}"), 1)

    def test_proof_stays_in_the_statement_row(self):
        source, _ = review_pdf.latex(self.data)
        between = source.split(r"\end{inference}", 1)[1].split(r"\begin{proof}", 1)[0]
        self.assertNotIn(r"\switchcolumn", between)

    def test_nested_proof_and_commented_boundaries(self):
        article = self.data / "temperature.tex"
        prefix = article.read_text().split(r"\begin{proof}", 1)[0]
        article.write_text(prefix + r"""\begin{proof} % \end{proof}
\begin{proof} A subclaim. \end{proof}
Hence the result. % \begin{enumerate}
\end{proof}
Following discussion.
""")
        source, _ = review_pdf.latex(self.data)
        proof = source.split("Following discussion.", 1)[0]
        self.assertNotIn(r"\switchcolumn", proof.split(r"\end{inference}", 1)[1].rsplit(r"\end{proof}", 1)[0])
        self.assertIn(r"\switchcolumn", proof.rsplit(r"\end{proof}", 1)[1])

    def statement(self, opening, before=""):
        """The first statement of the example, opened and preceded as given; the copy, and its first result."""
        article = self.data / "temperature.tex"
        text = article.read_text()
        books = json.loads((self.data / "books.json").read_bytes())
        first = books[0]["claims"][0]
        rows = text.split("\n")
        old = rows[first["line"] - 1]
        env = re.match(r"\\begin\{([a-z]+)\}", old)[1]
        new = opening.replace("ENV", env)
        rows[first["line"] - 1] = before + new
        shift, grown = before.count("\n"), new.count("\n")
        for claim in books[0]["claims"]:
            late = claim is not first
            claim["line"] += shift + grown * late
            claim["end"] += shift + grown
            if claim.get("proof"):
                claim["proof"][0] += shift + grown
        article.write_text("\n".join(rows))
        (self.data / "books.json").write_text(json.dumps(books))
        terms = json.loads((self.data / "atlas.json").read_bytes())
        terms[0]["at"] = 0      # about the statement as a whole
        (self.data / "atlas.json").write_text(json.dumps(terms))
        for claim in books[0]["claims"]:
            claim["ids"] = [0]
        (self.data / "books.json").write_text(json.dumps(books))
        return review_pdf.latex(self.data)[0]

    def test_number_stands_after_the_title(self):
        for opening in (
            r"\begin{ENV}[Title]",
            r"\begin{ENV} [Title]",
            "\\begin{ENV}\n  [Title]",
            "\\begin{ENV}% note\n[Title]",
            r"\begin{ENV}[Title on $[0,1)$]",
        ):
            with self.subTest(opening):
                self.setUp()
                source = self.statement(opening)
                self.assertRegex(source, r"\[Title[^\n]*\]\\marktarget\{1\}")
        self.setUp()
        self.assertRegex(self.statement(r"\begin{ENV}"), r"\\begin\{[a-z]+\}\\marktarget\{1\}")

    def test_lists_opened_by_macros(self):
        for before in ("\\bi\n\\item one\n\\end{itemize}\n", "\\newcommand{\\bi}{\\begin{itemize}}\n\\bi\n\\item one\n\\end{itemize}\n"):
            with self.subTest(before):
                self.setUp()
                source = self.statement(r"\begin{ENV}[Title]", before)
                self.assertEqual(source.count(r"\item one"), 1)
                # the list and the statement after it are rows of their own
                self.assertIn(r"\switchcolumn", source.split(r"\end{itemize}", 1)[1].split(r"[Title]", 1)[0])

    def test_nested_let_keeps_its_lines(self):
        self.lean()
        nested = LEAN.replace("    let w := p.width\n", "    let w := let x := p.width\n      let y := x + 0\n      y\n")
        (self.data / "lean/Demo.lean").write_text(nested)
        text = [line for _, line in printed(review_pdf.latex(self.data)[0])]
        at = text.index("let w := let x := p.width")
        self.assertEqual(text[at + 1:at + 3], ["let y := x + 0", "y"])

    def test_combining_accent_in_a_formula(self):
        terms = json.loads((self.data / "atlas.json").read_bytes())
        terms[0]["scope"] = "The bound uses λ̇₃(0) > 0 and x̄ = y."
        (self.data / "atlas.json").write_text(json.dumps(terms))
        source, _ = review_pdf.latex(self.data)
        self.assertIn(r"\dot{λ}_{3}", source)
        self.assertNotIn("\u0307", source)

    def test_private_folder_is_marked_and_never_added(self):
        self.lean()
        folder = self.root / "project"
        folder.mkdir()
        head, tail = LEAN.split("variable", 1)
        (folder / "Pairs.lean").write_text(head + "end Demo\n")
        (self.data / "lean/Demo.lean").write_text("namespace Demo\n" + "\n" * 5 + "variable" + tail)
        self.assertEqual(review_pdf.latex(self.data)[1]["definitions"], 0)
        source, counts = review_pdf.latex(self.data, lean=folder)
        self.assertEqual(counts["definitions"], 3)
        self.assertIn("from the project folder, not in the atlas", source)
        with patch("sys.argv", ["proof-atlas", "review-pdf", str(self.data), str(self.root / "out"), "--add", "--lean", str(folder)]):
            with patch("sys.stderr"), self.assertRaises(SystemExit):
                cli.main()
        self.assertFalse((self.root / "out").exists())

    def test_added_copy_is_tied_to_the_article(self):
        def typeset(source, output):
            output.write_bytes(b"%PDF-1.5 copy")
            return {"missing_glyphs": 0, "undefined_references": 0}

        with patch.object(review_pdf, "typeset", typeset):
            with patch("sys.argv", ["proof-atlas", "review-pdf", str(self.data), str(self.root / "out"), "--add"]), patch("builtins.print"):
                cli.main()
        names = [row["path"] for row in project.validate(self.data)]
        self.assertIn("review/temperature-review.pdf", names)
        config = json.loads((self.data / "atlas.config.json").read_text())
        copy = config["review"]["temperature.tex"]
        self.assertEqual(copy["sha256"], hashlib.sha256(b"%PDF-1.5 copy").hexdigest())
        for change in ({"source": "0" * 64}, {"sha256": "0" * 64}, {"file": "temperature.tex"}, {"file": "gone.pdf"}):
            config["review"]["temperature.tex"] = {**copy, **change}
            (self.data / "atlas.config.json").write_text(json.dumps(config))
            with self.assertRaisesRegex(ValueError, "review"):
                project.validate(self.data)

    def test_clear_refusals(self):
        article = self.data / "temperature.tex"
        text = article.read_text()
        article.write_text(text + "\\includegraphics{plot.pdf}\n")
        with self.assertRaisesRegex(ValueError, "--folder"):
            review_pdf.latex(self.data)
        source, _ = review_pdf.latex(self.data, folder=self.root)
        self.assertIn((self.root / "plot.pdf").resolve().as_posix(), source)
        article.write_text("\\endinput\n# Title\n")
        with self.assertRaisesRegex(ValueError, "Markdown"):
            review_pdf.latex(self.data)
        with self.assertRaisesRegex(ValueError, "outside"):
            review_pdf.write(self.data, self.data / "copies")
        with patch("shutil.which", return_value=None), self.assertRaisesRegex(ValueError, "Tectonic"):
            review_pdf.typeset("", self.root / "x.pdf")

    def test_tex_output(self):
        ((name, path, _),) = review_pdf.write(self.data, self.root / "out", tex=True)
        self.assertEqual((name, path.name), ("temperature.tex", "temperature-review.tex"))
        self.assertIn(r"\begin{paracol}{3}", path.read_text())

    @unittest.skipUnless(shutil.which("tectonic"), "needs Tectonic")
    def test_pdf(self):
        terms = json.loads((self.data / "atlas.json").read_bytes())
        terms[0]["scope"] = "R ⊂ {x·n₀ ≥ 0}"
        (self.data / "atlas.json").write_text(json.dumps(terms))
        ((_, path, counts),) = review_pdf.write(self.data, self.root / "out")
        self.assertTrue(path.read_bytes().startswith(b"%PDF"))
        self.assertEqual((counts["missing_glyphs"], counts["undefined_references"]), (0, 0))


if __name__ == "__main__":
    unittest.main()
