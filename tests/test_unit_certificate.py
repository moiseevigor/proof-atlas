import unittest
from copy import deepcopy
from pathlib import Path
import tempfile

from proof_atlas import starter
from proof_atlas.unit_review import compare_units, snapshot, differences
from proof_atlas.unit_certificate import theorem, literals, row_routes
from proof_atlas.tracing import instrument


class RegisterCertificateTest(unittest.TestCase):
    def test_self_comparison(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "data"
            starter.init(root, example="units")
            before = snapshot(root, "counts")
            report = differences(before, before)
            source, checks = theorem(before, before, report)
            self.assertEqual(len(checks), 8)
            self.assertIn("common.length = 6", source)
            self.assertIn("pairs.filter (fun p => p.2.2.1 != p.2.2.2) = []", source)
            self.assertIn("(stats original == stats revised) = true", source)
            self.assertEqual(instrument(source, [span for _, span in checks]).count("abbrev atlasMark"), 8)

    def test_literal_boundary(self):
        for line in ["| 2 | 4 | --", '| 2 | " |', "| 2 | 4 |\n", "| 2 | 4 | extra", "| 2 | 4 |\u00a0"]:
            with self.assertRaisesRegex(ValueError, "complete numeric rows"):
                literals(dict(records={2: {}}, raw_lines=[line]))
        self.assertEqual(literals(dict(records={2: {}}, raw_lines=["| 2 |\t4 |"])), '["| 2 |\\t4 |"]')

    def test_extract_from_source(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "data"
            starter.init(root, example="units")
            before = snapshot(root, "counts")
            self.assertEqual(before["first_line"], 8)
            self.assertEqual(before["raw_lines"][0], "| 14 | 101 | 31 | 8 |")
            source, checks = theorem(before, before, differences(before, before), transcribe=True)
            self.assertEqual(len(checks), 10)
            self.assertEqual(source.count('"| 14 | 101 | 31 | 8 |"'), 2)
            self.assertIn("decode newLines", source)
            self.assertEqual(instrument(source, [span for _, span in checks]).count("abbrev atlasMark"), 10)

    def test_row_binding(self):
        packet = dict(
            type=1,
            kind=[9, 8],
            children=[[], [0, 0, 0]],
            payloads=[dict(literalKind="strVal", value="| 1 | 2 |"), dict(declName="oldLines")],
        )
        side = dict(raw_lines=["| 1 | 2 |"], first_line=5)
        self.assertEqual(row_routes(packet, side, "oldLines")[0]["route"], "type/value")
        changed = deepcopy(side)
        changed["raw_lines"][0] = "| 1 | 3 |"
        with self.assertRaisesRegex(ValueError, "row strings"):
            row_routes(packet, changed, "oldLines")

    def test_site_required(self):
        with self.assertRaisesRegex(ValueError, "site"):
            compare_units("unused", "unused", compile_sources=True)
