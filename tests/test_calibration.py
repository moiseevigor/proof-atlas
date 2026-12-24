import gzip
import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas import starter, project
from proof_atlas.calibration import render_change, TESTS, WITNESSES
from proof_atlas.tracing import source_routes


class CalibrationTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "data"
        starter.init(self.root, example="calibration")
        self.statement = json.loads((self.root / "annotations.json").read_bytes())["statements"][0]
        self.packet = json.loads(gzip.decompress((self.root / "terms/0.gz").read_bytes()))
        self.routes = source_routes(self.packet)

    def test_links(self):
        html = render_change(self.statement, [0], 0, self.routes)
        self.assertIn(html, (self.root / "read/0-0.html").read_text())
        self.assertEqual(len(self.packet["trace"]["spans"]), 14)
        for span in TESTS:
            [path] = [p for p in self.routes[span] if p.startswith("type/")]
            self.assertIn(path, html)
        for span in WITNESSES:
            self.assertTrue(all(p.startswith("value/") for p in self.routes[span]))
            self.assertIn(next(iter(self.routes[span])), html)

    def test_controls(self):
        for v in ("1/2", "", 0.5, "1e2", "0.1234567890123"):
            s = dict(self.statement, change_example=dict(self.statement["change_example"], q=v))
            with self.assertRaisesRegex(ValueError, "exact calibration"):
                render_change(s, [0], 0, self.routes)
        with self.assertRaisesRegex(ValueError, "trace"):
            render_change(self.statement, [0], 0, dict(self.routes, **{TESTS[0]: {}}))
        with self.assertRaisesRegex(ValueError, "possibleChange"):
            render_change(dict(self.statement, formal={}), [0], 0, self.routes)

    def test_archive_source(self):
        file = Path(__file__).resolve().parents[1] / "examples/calibration/Change.lean"
        self.assertEqual(file.read_text().strip(), self.packet["lean"])
        project.validate(self.root, packets=True)
