from io import BytesIO
from pathlib import Path
import tempfile
import unittest
from zipfile import ZipFile, ZipInfo

from proof_atlas import project_source, project, starter, read


class SourceTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.paper = self.root / "atlas"
        starter.init(self.paper)
        self.archive = self.root / "paper.zip"
        project.pack(self.paper, self.archive)

    def test_only_edition_is_published(self):
        (self.root / "private.txt").write_text("outside")
        for layout in ("atlas", "atlas/pyramid/public", "se2/pyramid/public"):
            target = self.root / layout
            if target != self.paper:
                old = self.paper.rename(self.root / "move")
                target.parent.mkdir(parents=True, exist_ok=True)
                self.paper = old.rename(target)
            with project_source(self.root) as edition:
                self.assertEqual(edition, self.paper)
                output = self.root / (layout.split("/")[0] + str(len(layout)) + ".zip")
                project.pack(edition, output)
                self.assertEqual(output.read_bytes(), self.archive.read_bytes())

    def test_ambiguous_and_unknown(self):
        second = self.root / "se2/pyramid/public"
        starter.init(second)
        with self.assertRaisesRegex(ValueError, "Select one"):
            with project_source(self.root):
                self.fail()
        with project_source(second) as resolved:
            self.assertEqual(second, resolved)
        with self.assertRaisesRegex(ValueError, "missing"):
            with project_source(self.root / "se2"):
                self.fail()

    def test_no_implicit_symlinks(self):
        target = self.paper.rename(self.root / "another")
        self.paper.symlink_to(target, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "Symlink"):
            with project_source(self.root):
                self.fail()

    def test_zip_path_or_host_stream(self):
        with project_source(self.archive) as folder:
            self.assertEqual(project.validate(folder, packets=True), project.validate(self.paper))
        self.assertFalse(folder.exists())
        stream = BytesIO()
        with ZipFile(stream, "w") as out, ZipFile(self.archive) as data:
            out.writestr("article/app.js", b"old")
            for name in data.namelist():
                out.writestr("article/" + name, data.read(name))
        with project_source(stream) as folder:
            project.build(folder, self.root / "site")
            self.assertEqual((self.root / "site/app.js").read_bytes(), read("app.js"))
        self.assertFalse(stream.closed)
        self.assertFalse(folder.exists())

    def test_reject_unsafe_and_mixed_archives(self):
        link = ZipInfo("article/link")
        link.external_attr = 0o120777 << 16
        for extra in (
            "../escape",
            "/absolute",
            "article/../../escape",
            "article/a\\b",
            "article//file",
            "other/atlas.config.json",
            "sibling",
            link,
        ):
            stream = BytesIO()
            with ZipFile(stream, "w") as out:
                out.writestr("article/atlas.config.json", "{}")
                out.writestr(extra, "bad")
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                with project_source(stream):
                    self.fail()

    def test_duplicate_and_damaged(self):
        stream = BytesIO(self.archive.read_bytes())
        with ZipFile(stream, "a") as out, self.assertWarns(UserWarning):
            out.writestr("atlas.json", "[]")
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            with project_source(stream):
                self.fail()
        with project_source(self.archive) as folder:
            (folder / "terms/0.gz").write_bytes(b"bad")
            with self.assertRaises(OSError):
                project.validate(folder, packets=True)
