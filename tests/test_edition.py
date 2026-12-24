import io
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from proof_atlas import project, read, starter
from proof_atlas.edition import Edition


class HostEdition(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.data = self.root / "atlas"
        starter.init(self.data)

    def test_exact_snapshot(self):
        (self.data / "app.js").write_text("stale")
        (self.data / ".hidden").write_text("hidden")
        (self.root / "private.txt").write_text("private")
        snapshot = Edition(self.root)
        self.assertEqual(snapshot.read(""), read("index.html"))
        self.assertEqual(snapshot.read("app.js"), read("app.js"))
        for name in (".hidden", "private.txt", "../private.txt", "./app.js", "/app.js", "terms/../app.js"):
            self.assertIsNone(snapshot.read(name))
        packet = self.data / "terms/0.gz"
        saved = packet.read_bytes()
        packet.write_bytes(b"broken")
        self.assertEqual(snapshot.read("terms/0.gz"), saved)
        with self.assertRaises((OSError, ValueError)):
            Edition(self.data)

    def test_zip_outlives_input(self):
        archive = self.root / "a.zip"
        project.pack(self.data, archive)
        with io.BytesIO(archive.read_bytes()) as source:
            edition = Edition(source)
        self.assertEqual(edition.read("books.json"), (self.data / "books.json").read_bytes())

    def test_changed_during_load(self):
        rows = project.validate(self.data, packets=True)
        (self.data / "books.json").write_text("[]")
        with patch("proof_atlas.edition.validate", return_value=rows):
            with self.assertRaisesRegex(ValueError, "changed during loading"):
                Edition(self.data)
