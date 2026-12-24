from fractions import Fraction
from pathlib import Path
import unittest

from proof_atlas.citation_review import compare_link
from proof_atlas.concrete_cases import check, combine, panel, parse_cases


class ConcreteCases(unittest.TestCase):
    def test_exact_input(self):
        self.assertEqual(parse_cases(["0,-7/10,4/2"]), [(0, Fraction(-7, 10), 2)])
        for bad in [[""], ["1/0"], ["5.0"], ["1,-2/3, "], ["1/2", "2/4"], ["5\n#eval 0"]]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                parse_cases(bad)

    def test_explicit_compilation_and_names(self):
        with self.assertRaisesRegex(ValueError, "--compile"):
            compare_link(None, None, None, cases=["1"])
        for module, name, local in [("X\nimport Y", "y", "z"), ("X", "y;", "z"), ("X", "y", "a b")]:
            with self.assertRaisesRegex(ValueError, "identifiers"):
                check(Path(), Path(), dict(module=module, name=name), [local], [(1,)], "lean")

    def test_match_domains_and_arity(self):
        cases = parse_cases(["5"])
        with self.assertRaisesRegex(ValueError, "types"):
            combine(cases, [dict(domains=["Nat"])], [dict(domains=["Rat"])])
        with self.assertRaises(ValueError):
            combine(cases, [], [])

    def test_escape_and_direction(self):
        item = dict(domains=["Nat"], left="<script>", right="x", test="y", axioms=[], holds=True)
        rows = combine(parse_cases(["5"]), [item], [dict(item, holds=False)])
        html = panel(rows, dict(excerpt="<img>"), dict(excerpt="new"))
        self.assertNotIn("<script>", html)
        self.assertNotIn("<img>", html)
        for text in ("Different answers", "reverse implication", "forward implication"):
            self.assertIn(text, html)
