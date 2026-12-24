import gzip
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
from zipfile import ZipFile

from proof_atlas import project, starter, replay


def change_literal(root):
    """Both graphs agree with each other, but disagree with the displayed theorem."""
    path = root / "terms/0.gz"
    data = json.loads(gzip.decompress(path.read_bytes()))
    for graph in [data, data["trace"]["packet"]]:
        literal = next(p for p in graph["payloads"] if p.get("value") == "202")
        literal.update(value="203", repr="Lean.Literal.natVal 203")
    raw = json.dumps(data).encode()
    path.write_bytes(gzip.compress(raw))
    index = root / "atlas.json"
    terms = json.loads(index.read_bytes())
    terms[0]["sha"] = hashlib.sha256(raw).hexdigest()
    index.write_text(json.dumps(terms))
    ledger = root / "axioms.json"
    axioms = json.loads(ledger.read_bytes())
    axioms["index"] = hashlib.sha256(index.read_bytes()).hexdigest()
    ledger.write_text(json.dumps(axioms))
    config = root / "atlas.config.json"
    settings = json.loads(config.read_bytes())
    settings["pins"]["axioms"] = hashlib.sha256(ledger.read_bytes()).hexdigest()
    config.write_text(json.dumps(settings))


class ReplayTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "article"
        starter.init(self.root)
        self.record = json.loads(Path(starter.__file__).with_name("warming.json").read_bytes())["rise"]

    def test_explicit_mode(self):
        with patch.object(replay.subprocess, "check_output") as run:
            for opts in [{}, dict(compile_sources=True, objects=[self.root])]:
                with self.assertRaises(ValueError):
                    replay.replay(self.root, **opts)
            run.assert_not_called()

    def test_strict_packet(self):
        for other in [{"n": True}, {"n": 1.0}, {"n": 1, "extra": 2}, {}]:
            with self.assertRaisesRegex(ValueError, "packet field"):
                replay.compare_packet({"n": 1}, other, "test")

    def test_rehashed_graph(self):
        change_literal(self.root)
        project.validate(self.root, packets=True)
        with (
            patch.object(replay.subprocess, "check_output", return_value="Lean (version 4.33.1, test)"),
            patch.object(replay, "compile_theorem", return_value=self.record),
        ):
            with self.assertRaisesRegex(ValueError, "packet field payloads"):
                replay.replay(self.root, compile_sources=True)

    def test_source_disagreement(self):
        p = self.root / "lean/Temperature.lean"
        p.write_text(p.read_text().replace("202", "203"))
        with (
            patch.object(replay.subprocess, "check_output", return_value="Lean (version 4.33.1, test)"),
            patch.object(replay, "compile_theorem") as run,
        ):
            with self.assertRaisesRegex(ValueError, "displayed source"):
                replay.replay(self.root, compile_sources=True)
            run.assert_not_called()

    def test_reject_wrong_object_before_export(self):
        folder = self.root.parent
        with ZipFile(folder / "archive.zip", "w") as archive:
            archive.writestr("compiled/Temperature.olean", b"incorrect")
        with patch.object(
            replay.subprocess, "check_output", return_value="Lean (version 4.33.1, test)"
        ) as run:
            with self.assertRaisesRegex(ValueError, "no compiled object matching"):
                replay.replay(self.root, objects=[folder / "archive.zip"])
            self.assertEqual(run.call_count, 1)

    def test_mismatch_report(self):
        with (
            patch.object(replay.subprocess, "check_output", return_value="Lean (version 4.33.1, test)"),
            patch.object(replay, "compile_theorem", return_value=self.record),
        ):
            self.record["olean_sha"] = "0" * 64
            self.assertFalse(replay.replay(self.root, compile_sources=True)["results"][0]["object_identical"])
            self.record["axioms"] = ["sorryAx"]
            with self.assertRaisesRegex(ValueError, "axiom report"):
                replay.replay(self.root, compile_sources=True)
