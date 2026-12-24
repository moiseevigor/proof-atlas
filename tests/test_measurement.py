import json
from itertools import product
from pathlib import Path
import unittest

from proof_atlas.tracing import instrument
from proof_atlas.manuscript import annotate
from proof_atlas.measurement import derive, extract

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"


class MeasurementTest(unittest.TestCase):
    def setUp(self):
        plan = json.loads((EXAMPLES / "measurement.json").read_bytes())
        self.items = {s["id"]: s for s in plan["statements"]}
        self.claim = self.items["rise"]
        self.spec = self.claim["measurement"]

    def test_explicit_compilation(self):
        with self.assertRaisesRegex(ValueError, "--compile"):
            annotate(EXAMPLES / "probe.tex", EXAMPLES / "measurement.json", "unused")

    def test_corners(self):
        for a, b, r in product((-11, 0, 9), (-4, 0, 10), (0, 1, 3)):
            self.items["readings"]["excerpt"] = f"recorded ${a}U and\n${b}U"
            self.items["error"]["excerpt"] = f"at most ${r}U"
            self.claim["excerpt"] = "at most $-10U at least $7U"
            self.spec["suffix"] = "U"
            fields, _ = derive(self.claim, self.items, 2)
            samples = [(a - e, b - f) for e, f in product((-r, 0, r), repeat=2)]
            expected = [
                all(x <= -10 for x, y in samples),
                all(y >= 7 for x, y in samples),
                all(x < y for x, y in samples),
            ]
            self.assertEqual([row[-1] == "Guaranteed" for row in fields["table"]["rows"]], expected)

    def test_reject_bad_selections(self):
        for key, bad in [
            ("suffix", "K"),
            ("radius", ["error", "at most $0."]),
            ("first", "ab"),
            ("lower", ["error", "at most $"]),
            ("other", []),
        ]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                extract({**self.spec, key: bad}, self.items, "rise")
        error = self.items["error"]
        original = error["excerpt"]
        for invalid in [original * 2, original.replace("0.2", "-0.2"), original.replace("0.2", "2e-1")]:
            error["excerpt"] = invalid
            with self.assertRaises(ValueError):
                extract(self.spec, self.items, "rise")

    def test_bounded_drift(self):
        self.spec.update(drift=["error", "change $"], suffix="U", unit="U")
        self.claim["excerpt"] = "at most $1U at least $2U"
        for a, b, r, d in product((-1, 0, 2), (0, 1, 3), range(3), range(6)):
            self.items["readings"]["excerpt"] = f"recorded ${a}U and\n${b}U"
            self.items["error"]["excerpt"] = f"at most ${r}U change ${d}U"
            fields, source = derive(self.claim, self.items, 3)
            instrument(source, [entry["lean"] for entry in fields["alignment"]])
            samples = [(a - e, b - f) for e, f in product(range(-r, r + 1), repeat=2) if abs(e - f) <= d]
            minimum = min(y - x for x, y in samples)
            expected = [all(x <= 1 for x, y in samples), all(y >= 2 for x, y in samples), minimum > 0]
            self.assertEqual([row[-1] == "Guaranteed" for row in fields["table"]["rows"]], expected)
            self.assertIn(f"minimum change is {minimum} U", fields["proof"])
            self.assertEqual(fields["answer"].startswith("Yes"), (a + r, b - r) in samples)
        self.items["error"]["excerpt"] = "at most $2U change $-1U"
        with self.assertRaisesRegex(ValueError, "Negative"):
            derive(self.claim, self.items, 3)
