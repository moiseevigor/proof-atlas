"""One ordinary compiled module supplies several mapped manuscript statements."""

import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas import citations, project, replay, starter
from proof_atlas.lean import module_links


class SharedModuleTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "data"
        starter.init(self.root, example="weighing")
        self.terms = json.loads((self.root / "atlas.json").read_bytes())

    def repin(self):
        def replace(name, obj):
            data = json.dumps(obj).encode()
            (self.root / name).write_bytes(data)
            return hashlib.sha256(data).hexdigest()

        ledger = json.loads((self.root / "axioms.json").read_bytes())
        config = json.loads((self.root / "atlas.config.json").read_bytes())
        ledger["index"] = replace("atlas.json", self.terms)
        config["pins"]["axioms"] = replace("axioms.json", ledger)
        replace("atlas.config.json", config)

    def test_module(self):
        jobs, axioms = replay.source_jobs(self.root, self.terms)
        self.assertEqual(len(jobs), 5)
        self.assertEqual(len({t["hash"] for t in self.terms}), 1)
        self.assertEqual(len(axioms), 5)
        original = (Path(__file__).resolve().parents[1] / "examples/weighing/Weighing.lean").read_bytes()
        for i, term, source, packet in jobs:
            self.assertEqual(source, original)
            self.assertTrue(
                source.decode().splitlines()[term["line"] - 1].startswith("theorem " + term["name"] + " ")
            )
            self.assertEqual(packet["name"], term["name"])
        audit = citations.audit(self.root, arguments=True)
        self.assertEqual(audit["unlisted"], [])
        self.assertEqual(audit["counts"], dict(direct=4, indirect=1))
        chain = next(e["proof"] for e in audit["citations"] if e["status"] == "indirect")
        self.assertEqual([(r["origin"], r["target"]) for r in chain], [(4, 3), (3, 2), (2, 0)])
        self.assertEqual(len(audit["calls"]), 4)

    def test_removed_link(self):
        self.terms[3]["links"]["value"].clear()
        self.repin()
        with self.assertRaisesRegex(ValueError, "shared module links"):
            project.validate(self.root)

    def test_conflicting_object(self):
        self.terms[2]["hash"] = "a" * 64
        self.repin()
        with self.assertRaisesRegex(ValueError, "object hashes"):
            project.validate(self.root)

    def test_both_roots_and_repeated_occurrences(self):
        packet = dict(kind=[4, 5], payloads=[dict(name="first"), {}], children=[[], [0, 0]], type=0, value=1)
        self.assertEqual(
            module_links(packet, dict(first=1, second=0)), {"type": {"1": ""}, "value": {"1": "/fn"}}
        )

    def test_incomplete_axiom_commands(self):
        path = self.root / "lean/Weighing.lean"
        path.write_text(path.read_text().replace("#print axioms symmetricChange\n", ""))
        with self.assertRaisesRegex(ValueError, "axiom command"):
            replay.source_jobs(self.root, self.terms)
