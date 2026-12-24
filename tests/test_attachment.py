import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from zipfile import ZipFile

import proof_atlas as atlas
from proof_atlas import project, starter, study


class AttachmentTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.source = self.root / "original"
        self.copy = self.root / "copy"
        starter.init(self.source, example="replay")
        self.report = self.root / "report.json"
        self.obj, self.src = study.read_plan("replay")["reports"]
        self.report.write_text(json.dumps(self.src))
        self.archive = self.root / "attached.zip"
        project.pack(self.source, self.archive, report=self.report)
        with ZipFile(self.archive) as z:
            self.assertFalse(set(z.namelist()) & atlas.FILES)
            z.extractall(self.copy)
        self.config = self.copy / atlas.CONFIG

    def test_roundtrip(self):
        rows = project.validate(self.copy)
        seen = []

        def read(name):
            seen.append(name)
            return (self.copy / name).read_bytes()

        atlas.check([dict(row, size=5, type="test") for row in reversed(rows)], read)
        self.assertEqual(set(seen), set(atlas.INDEX))
        self.assertEqual(len(seen), 4)
        attachment = json.loads(self.config.read_bytes())["replayEvidence"]
        self.assertEqual(json.loads(attachment["report"]), self.src)
        self.assertEqual(attachment["original"].encode(), (self.source / atlas.CONFIG).read_bytes())
        for i, report in enumerate([None, self.report]):
            dest = self.root / f"{i}.zip"
            project.pack(self.copy, dest, report=report)
            self.assertEqual(self.archive.read_bytes(), dest.read_bytes())
        self.report.write_text(json.dumps(self.obj))
        dest = self.root / "objects.zip"
        project.pack(self.copy, dest, report=self.report)
        with ZipFile(dest) as z:
            evidence = json.loads(z.read(atlas.CONFIG))["replayEvidence"]
            self.assertEqual(json.loads(evidence["report"]), self.obj)
            self.assertEqual(evidence["original"], attachment["original"])

    def test_wrong_edition(self):
        (self.copy / "extra.txt").write_text("different")
        with self.assertRaisesRegex(ValueError, "metadata"):
            project.validate(self.copy)
        (self.source / "extra.txt").write_text("different")
        output = self.root / "bad.zip"
        with self.assertRaisesRegex(ValueError, "metadata"):
            project.pack(self.source, output, report=self.report)
        self.assertFalse(output.exists())

    def test_changed_config_and_report(self):
        original = self.config.read_bytes()
        config = json.loads(original)
        config["name"] = "Different"
        self.config.write_text(json.dumps(config))
        with self.assertRaisesRegex(ValueError, "settings"):
            project.validate(self.copy)
        config = json.loads(original)
        evidence = config["replayEvidence"]
        evidence["report"] += " "
        self.config.write_text(json.dumps(config))
        with self.assertRaisesRegex(ValueError, "digest"):
            project.validate(self.copy)
        self.src["results"][0]["packet"] = "0" * 64
        evidence["report"] = json.dumps(self.src)
        evidence["sha256"] = hashlib.sha256(evidence["report"].encode()).hexdigest()
        self.config.write_text(json.dumps(config))
        with self.assertRaisesRegex(ValueError, "declaration"):
            project.validate(self.copy)

    def test_bistro_export(self):
        rows = project.validate(self.copy)
        (self.copy / "index.html").write_bytes(b"old reader")
        manifest = self.copy / "bistro-manifest.json"
        manifest.write_text(json.dumps(dict(schema="bistro-assets/1", contract=atlas.CONTRACT, files=rows)))
        self.assertEqual(project.validate(self.copy), rows)
        output = self.root / "again.zip"
        project.pack(self.copy, output)
        self.assertEqual(output.read_bytes(), self.archive.read_bytes())
        (self.copy / "added.txt").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "Bistro manifest"):
            project.validate(self.copy)

    def test_reader(self):
        out = self.root / "reader"
        version = atlas.export_reader(out)
        self.assertEqual(version, atlas.about()["version"])
        manifest = json.loads((out / "template.json").read_bytes())
        self.assertEqual(manifest, atlas.template())
        for name, digest in manifest["files"].items():
            self.assertEqual(hashlib.sha256((out / "files" / name).read_bytes()).hexdigest(), digest)
        with self.assertRaises(FileExistsError):
            atlas.export_reader(out)
