import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas import starter
from proof_atlas.frequency_certificate import derive


class FrequencyCertificateTest(unittest.TestCase):
    def setUp(self):
        base = Path(__file__).resolve().parents[1] / "examples/admissions"
        self.raw = (base / "UCBAdmissions.csv").read_bytes()
        self.statement = json.loads((base / "audit.json").read_bytes())["statements"][1]

    def test_reordered_records_and_columns(self):
        rows = [line.split(",") for line in self.raw.decode().splitlines()]
        reordered = [rows[0], *reversed(rows[1:])]
        raw = "\r\n".join(",".join(reversed(row)) for row in reordered).encode()
        fields, source = derive(self.statement, {}, 1, raw=raw)
        self.assertIn("audit 2 2 24 23 512 825", source)
        self.assertIn('((fields 0)[0]? = some "Freq".toList)', source)
        self.assertEqual(len([s for s in fields["alignment"] if "cell" in s]), 12)

    def test_reject_unsupported_data(self):
        for raw in [
            self.raw.replace(b"512", b"0512"),
            self.raw.replace(b"Male", b'"Male"'),
            self.raw.replace(b"rownames", b"row\\names"),
        ]:
            with self.assertRaises(ValueError):
                derive(self.statement, {}, 1, raw=raw)

    def test_packaged_input_links(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "data"
            starter.init(root, example="admissions-audit")
            self.assertEqual((root / "datasets/UCBAdmissions.csv").read_bytes(), self.raw)
            page = (root / "read/0-1.html").read_text()
            self.assertEqual(page.count("data-source-route="), 33)
            self.assertEqual(page.count("data-cell-route="), 12)
            self.assertEqual(len(json.loads((root / "atlas.json").read_bytes())), 2)
