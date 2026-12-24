import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas import project, replay, starter


class ReportTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.data = root / "paper"
        starter.init(self.data)
        self.site = root / "site"
        self.path = root / "report.json"
        terms = json.loads((self.data / "atlas.json").read_bytes())
        t = terms[0]
        self.row = dict(index=0, name=t["name"], packet=t["sha"], object=t["hash"])
        self.report = replay.report_data(
            "objects", "Lean (version 4.33.1, test)", project.validate(self.data), terms, [self.row]
        )

    def build(self):
        self.path.write_text(json.dumps(self.report))
        project.build(self.data, self.site, report=self.path)

    def test_optional(self):
        self.build()
        self.assertIn(b'id="replayReport"', (self.site / "index.html").read_bytes())
        self.assertEqual(project.validate(self.data), project.validate(self.site))
        clean = self.site.parent / "clean"
        project.build(self.site, clean)
        self.assertNotIn(b'id="replayReport"', (clean / "index.html").read_bytes())

    def test_same_terms_changed_edition(self):
        config = self.data / "atlas.config.json"
        config.write_bytes(config.read_bytes() + b"\n")
        with self.assertRaisesRegex(ValueError, "metadata"):
            self.build()
        self.assertFalse(self.site.exists())

    def test_invalid_report(self):
        for target, fields in [
            (self.row, dict(index=False, name="other", object="0" * 64, packet="0" * 64)),
            (
                self.report,
                dict(
                    lean="Lean (version 4.33.1, </script>)",
                    scope="Verified",
                    mode="unknown",
                    results=[],
                    modules=True,
                    exporter_sha256="1" * 64,
                ),
            ),
        ]:
            for field, value in fields.items():
                with self.subTest(field=field):
                    old = target[field]
                    target[field] = value
                    with self.assertRaises(ValueError):
                        self.build()
                    target[field] = old

    def test_source_report(self):
        terms = json.loads((self.data / "atlas.json").read_bytes())
        jobs, ledger = replay.source_jobs(self.data, terms)
        _, term, source, packet = jobs[0]
        self.row.update(
            archived_object=self.row.pop("object"),
            source=replay.sha(source),
            fresh_object="0" * 64,
            object_identical=False,
            spans=len(packet["trace"]["spans"]),
            axioms=ledger[term["name"]],
        )
        self.report = replay.report_data(
            "source", self.report["lean"], project.validate(self.data), terms, [self.row]
        )
        for key, value in dict(
            source="0" * 64, spans=0, axioms=["sorryAx"], object_identical=True, fresh_object="bad"
        ).items():
            old = self.row[key]
            self.row[key] = value
            with self.assertRaises(ValueError):
                self.build()
            self.row[key] = old
        self.build()
