"""Cross-check the exported calibration record without trusting its answer."""

from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from proof_atlas.change_case import calculate, certify, derive, KEYS


class ChangeCaseTest(unittest.TestCase):
    def setUp(self):
        self.inputs = dict(zip(KEYS, "10 10.6 -0.2 0.3 -0.1 0.4 -0.2 0.15 0.45".split(), strict=True))

    def test_numeric(self):
        record = calculate(self.inputs)
        self.assertEqual(record["interval"], ["0.45", "0.8"])
        self.assertEqual(record["witness"], dict(x="10.2", y="10.65", e="-0.2", f="-0.05"))
        self.assertEqual(calculate(self.inputs | dict(q="0.8"))["witness"]["e"], "0.1")
        self.assertIsNone(calculate(self.inputs | dict(q="0.449999999999"))["witness"])
        self.assertIsNone(calculate(self.inputs | dict(u="-1"))["interval"])
        self.assertEqual(calculate(self.inputs | dict(s="0", t="0"))["interval"], ["0.6", "0.6"])

    def test_grid(self):
        for l, u, m, v, s, t in product(range(-1, 2), repeat=6):
            changes = {3 + e - f for e in range(l, u + 1) for f in range(m, v + 1) if s <= f - e <= t}
            for q in range(7):
                fields = dict(zip(KEYS, map(str, (-1, 2, l, u, m, v, s, t, q)), strict=True))
                record = calculate(fields)
                self.assertEqual(
                    record["interval"], [str(min(changes)), str(max(changes))] if changes else None
                )
                self.assertEqual(record["witness"] is not None, q in changes)

    def test_reject_modified_record(self):
        record = calculate(self.inputs)
        for patch in (
            dict(z="0"),
            dict(interval=["0.44", "0.8"]),
            dict(witness=None),
            dict(witness=record["witness"] | dict(x="11")),
            dict(schema="other"),
            dict(source="untrusted"),
        ):
            with self.assertRaisesRegex(ValueError, "Changed calibration"):
                derive(dict(change_case=record | patch), None, 0)
        for text in ("1e3", "0.40", "0.0000000000001", "0\n#eval 1", 1.5, False):
            with self.assertRaisesRegex(ValueError, "normalized"):
                calculate(self.inputs | dict(q=text))

    def test_ambiguous_record(self):
        with TemporaryDirectory() as tmp:
            file = Path(tmp) / "case.json"
            out = Path(tmp) / "result"
            file.write_text('{"inputs": {}, "inputs": {}}')
            with self.assertRaisesRegex(ValueError, "Duplicate"):
                certify(file, out)
            self.assertFalse(out.exists())

    def test_alignment(self):
        for q in ("0.45", "0.44"):
            fields, src = derive(dict(change_case=calculate(self.inputs | dict(q=q))), None, 0)
            for entry in fields["alignment"]:
                self.assertEqual(src.count(entry["lean"]), 1)
            self.assertIn("possibleChange a b l u m v s t r", src)
