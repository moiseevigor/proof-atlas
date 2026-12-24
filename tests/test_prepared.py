from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from proof_atlas import FILES, project, starter
from proof_atlas.edition import Edition, EditionUnavailable, PreparedEdition, prepare


class PreparedTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.data = self.root / "atlas"
        starter.init(self.data)
        self.output = self.root / "prepared"

    def test_equal_snapshots(self):
        (self.data / "old.txt").write_text("duplicate")
        (self.data / "copy.txt").write_text("duplicate")
        (self.data / "app.js").write_text("ignored")
        pin = prepare(self.root, self.output)
        archive = self.root / "article.zip"
        project.pack(self.data, archive)
        self.assertEqual(pin, prepare(archive, self.root / "second"))
        direct = Edition(archive)
        with patch("proof_atlas.edition.validate", side_effect=AssertionError):
            prepared = PreparedEdition(self.output, pin=pin)
            self.assertEqual(prepared.check_files(), len(direct._data))
            keys = [*direct._data, *FILES, "", "../manifest.json", "manifest.json", "objects", "./app.js"]
            with ThreadPoolExecutor(max_workers=4) as pool:
                self.assertEqual(list(pool.map(prepared.read, keys)), list(map(direct.read, keys)))
        self.assertLess(len(list((self.output / "objects").iterdir())), len(direct._data))

    def test_changed_files(self):
        pin = prepare(self.data, self.output)
        snapshot = PreparedEdition(self.output, pin=pin)
        name = "terms/0.gz"
        digest = hashlib.sha256(snapshot.read(name)).hexdigest()
        obj = self.output / "objects" / digest
        obj.write_bytes(b"bad")
        with self.assertRaisesRegex(EditionUnavailable, "Changed"):
            snapshot.read(name)
        with self.assertRaises(EditionUnavailable):
            snapshot.check_files()
        obj.rename(self.root / "removed")
        with self.assertRaisesRegex(EditionUnavailable, "Missing"):
            snapshot.read(name)
        self.assertIsNone(snapshot.read("objects/" + digest))

    def test_pin_and_reader_binding(self):
        pin = prepare(self.data, self.output)
        with self.assertRaisesRegex(ValueError, "host pin"):
            PreparedEdition(self.output, pin="0" * 64)
        with patch("proof_atlas.edition._reader_digest", return_value="1" * 64):
            with self.assertRaisesRegex(ValueError, "different reader"):
                PreparedEdition(self.output, pin=pin)
        path = self.output / "manifest.json"
        doc = json.loads(path.read_bytes())
        doc["files"]["books.json"] = "../outside"
        raw = json.dumps(doc).encode()
        path.write_bytes(raw)
        with self.assertRaisesRegex(ValueError, "host pin"):
            PreparedEdition(self.output, pin=pin)
        with self.assertRaisesRegex(ValueError, "digest"):
            PreparedEdition(self.output, pin=hashlib.sha256(raw).hexdigest())

    def test_prepare_requires_full_validation(self):
        with self.assertRaisesRegex(ValueError, "outside"):
            prepare(self.data, self.data / "prepared")
        packet = self.data / "terms/0.gz"
        packet.write_bytes(b"invalid")
        with self.assertRaises((ValueError, OSError)):
            prepare(self.data, self.output)
        self.assertFalse(self.output.exists())

    def test_source_race(self):
        rows = project.validate(self.data, packets=True)
        (self.data / "books.json").write_text("[]")
        with patch("proof_atlas.edition.validate", return_value=rows):
            with self.assertRaisesRegex(ValueError, "changed during preparation"):
                prepare(self.data, self.output)
        self.assertFalse((self.output / "manifest.json").exists())
