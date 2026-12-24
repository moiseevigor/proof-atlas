from itertools import product
import unittest

from proof_atlas.citations import chain_inventory, continuation


def term(*targets):
    return dict(links=dict(value={str(t): "/arg" for t in targets}, type={}))


class Continuations(unittest.TestCase):
    def test_find_alternative(self):
        terms = [term(1, 2), term(), term(3), term()]
        row = continuation(terms, [0], [1, 2], [3])
        self.assertEqual(row["status"], "alternate")
        self.assertEqual(row["common"], [2])
        self.assertEqual(row["left"][-1]["target"], row["right"][0]["origin"])
        self.assertEqual(row["left"][0]["route"], "value/arg")

    def test_split_and_statement(self):
        terms = [term(1), term(), term(3), term()]
        row = continuation(terms, [0], [1, 2], [3])
        self.assertEqual(row["status"], "split")
        self.assertEqual((row["incoming"], row["outgoing"]), ([1], [2]))
        terms[0]["links"] = dict(type={"2": "/body"}, value={})
        row = continuation(terms, [0], [1, 2], [3])
        self.assertEqual(row["status"], "gap")
        self.assertEqual(row["legs"], ["statement", "direct"])
        self.assertEqual(continuation(terms, [], [1, 2], [3])["status"], "unlinked")

    def test_shortest_and_tie(self):
        terms = [term(1, 2, 3), term(4), term(5), term(5), term(5), term()]
        row = continuation(terms, [0], [3, 2, 1, 1], [5])
        self.assertEqual(row["common"], [1, 2, 3])
        self.assertEqual(row["left"][-1]["target"], 2)

    def test_loops(self):
        book = dict(claims=[dict(ids=[0], cites={"1": 1})], passages=[dict(ids=[1], cites={"0": 2})])
        rows = chain_inventory([term(1), term(0)], [book])["paths"]
        self.assertEqual(len(rows), 2)
        self.assertTrue(all(r["repeated"] for r in rows))
        self.assertEqual(continuation([term(0)], [0], [0], [0])["status"], "gap")

    def test_exhaustive_three_nodes(self):
        # Independent transitive closure on all directed loop-free three-node graphs.
        edges = [(i, j) for i in range(3) for j in range(3) if i != j]
        subsets = [[i for i in range(3) if n >> i & 1] for n in range(1, 8)]
        for mask in range(64):
            links = {p for n, p in enumerate(edges) if mask >> n & 1}
            terms = [term(*(j for i, j in links if i == n)) for n in range(3)]
            paths = links | {(i, k) for i, j in links for h, k in links if j == h and i != k}
            for start, middle, end in product(subsets, repeat=3):
                row = continuation(terms, start, middle, end)
                expected = [
                    m
                    for m in middle
                    if any((a, m) in paths for a in start) and any((m, b) in paths for b in end)
                ]
                self.assertEqual(row["common"], expected, (links, start, middle, end, row))
                if expected:
                    self.assertIn(row["left"][-1]["target"], expected)
                    self.assertEqual(row["left"][-1]["target"], row["right"][0]["origin"])
