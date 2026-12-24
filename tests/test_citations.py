from pathlib import Path
import tempfile
import unittest

from proof_atlas.citations import audit, compare, constants
from proof_atlas.starter import init


def term(*targets, types=()):
    return dict(links=dict(value={str(t): "/arg" for t in targets}, type={str(t): "/domain" for t in types}))


class CitationTest(unittest.TestCase):
    def test_multi_source_and_overlap(self):
        terms = [term(2, 1), term(3), term(4), term(5), term(5), term()]
        result = compare(terms, [0, 3], [3, 5])
        self.assertEqual(result["shared"], [3])
        self.assertEqual(result["proof"], [dict(origin=3, target=5, route="value/arg")])
        self.assertEqual(compare(terms, [0], [5])["proof"][0]["target"], 1)
        self.assertEqual(compare(terms, [0], [5])["status"], "indirect")
        self.assertEqual(compare(terms, [0, 1], [1])["status"], "direct")
        self.assertEqual(compare(terms, [5], [0])["status"], "absent")

    def test_cycle_is_not_evidence_for_shared_row(self):
        terms = [term(0, 1), term(0)]
        result = compare(terms, [0], [0])
        self.assertEqual(result["status"], "shared")
        self.assertEqual(result["proof"], [])

    def test_statement_is_not_a_proof_step(self):
        terms = [term(types=[1]), term(2), term()]
        result = compare(terms, [0], [1])
        self.assertEqual(result["status"], "statement")
        self.assertEqual(result["statements"][0]["route"], "type/domain")
        self.assertEqual(compare(terms, [0], [2])["status"], "absent")

    def test_separate_roots_and_shared_nodes(self):
        packet = dict(
            kind=[4, 4, 5],
            children=[[], [], [1, 1]],
            payloads=[dict(name="A"), dict(name="B"), {}],
            type=0,
            value=2,
        )
        self.assertEqual(list(constants(packet, "type")), ["A"])
        self.assertEqual(list(constants(packet, "value")), ["B"])

    def test_unformalized(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "echo"
            init(root, example="echo")
            self.assertEqual(audit(root)["counts"], {"unlinked": 4})
