import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from proof_atlas.citations import audit, chain_inventory
from proof_atlas.helper_chains import graph, occurrences, stage
from proof_atlas.replay import sha


class HelperChains(unittest.TestCase):
    def setUp(self):
        self.terms = [dict(name=name, module="Proof") for name in "ABCD"]
        self.files = {"a": "Proof", "b": "Other"}
        self.refs = dict(A=["helper"], helper=["B"], B=["C"], C=[], D=["C"])
        self.bodies = [set(self.refs[k]) for k in "ABCD"]
        self.lines = [json.dumps(["a", [name, refs]]) for name, refs in self.refs.items()]
        self.books = [
            dict(
                claims=[dict(ids=[0], cites={"1": 1}), dict(ids=[1, 3], cites={"2": 1}), dict(ids=[2])],
                passages=[],
            )
        ]

    def test_graph(self):
        nodes, excluded = graph(self.terms, self.files, self.lines, self.bodies)
        self.assertFalse(excluded)
        row = chain_inventory(nodes, self.books)["paths"][0]
        self.assertEqual(row["common"], [1])
        self.assertEqual(row["left"][0]["target"], 4)
        self.assertEqual(nodes[4]["name"], "helper")

    def test_no_ambiguous_path(self):
        self.lines.append(json.dumps(["b", ["helper", ["B"]]]))
        nodes, excluded = graph(self.terms, self.files, self.lines, self.bodies)
        self.assertEqual(excluded, {"helper": ["Other", "Proof"]})
        self.assertEqual(chain_inventory(nodes, self.books)["counts"], {"gap": 1})

    def test_reject_ambiguous_or_mismatched_index(self):
        for lines in (
            self.lines[1:],
            self.lines + [self.lines[0]],
            self.lines + [json.dumps(["b", ["B", []]])],
        ):
            with self.assertRaisesRegex(ValueError, "owner or proof"):
                graph(self.terms, self.files, lines, self.bodies)
        self.bodies[0].add("other")
        with self.assertRaisesRegex(ValueError, "owner or proof"):
            graph(self.terms, self.files, self.lines, self.bodies)

    def test_immutable_objects(self):
        with TemporaryDirectory() as d:
            root = Path(d)
            source = root / "Proof.olean"
            source.write_bytes(b"bad")
            term = dict(module="Proof", hash=sha(b"good"))
            with self.assertRaisesRegex(ValueError, "no compiled object"):
                stage(root, [term], [root])
            source.write_bytes(b"good")
            stage(root, [term], [root])
            source.write_bytes(b"bad")
            self.assertEqual((root / "module0.olean").read_bytes(), b"good")
            with self.assertRaisesRegex(ValueError, "Conflicting"):
                stage(root, [term, dict(term, hash=sha(b"bad"))], [root])

    def test_occurrence_root(self):
        data = dict(
            value=2,
            type=0,
            kind=[4, 4, 5],
            children=[[], [], [1, 1]],
            payloads=[dict(name="X"), dict(name="Y"), {}],
        )
        self.assertEqual(occurrences(data), {"Y": "value/fn"})

    def test_flags(self):
        for kwargs in [dict(objects=["obj"]), dict(chains=True, site=Path("out"))]:
            with self.assertRaisesRegex(ValueError, "--chains"):
                audit("unused", **kwargs)
