import hashlib
import itertools
import json
import operator
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

from proof_atlas import bounds, starter
from proof_atlas.project import validate


class BoundTests(unittest.TestCase):
    def setUp(self):
        self.spec = json.loads(Path(bounds.__file__).with_name("expansion.json").read_bytes())

    def test_strictness_and_widening(self):
        items = [
            bounds.derive(self.spec["inputs"], t, i, self.spec["unit"])
            for i, t in enumerate(self.spec["tests"])
        ]
        self.assertEqual([s["kind"] for s, _, _ in items], ["bound", "counterexample", "counterexample"])
        self.assertIn("-x0 + x1 ≥ 41/10", items[0][1])
        self.assertIn("x0 = 679/10 ∧ x1 = 72", items[1][1])
        self.assertIn("¬ (-x0 + x1 > 41/10)", items[1][1])
        self.assertIn("-0.52", items[2][0]["proof"])

    def test_extremum_against_all_corners(self):
        inputs = [
            dict(label=str(i), center=str(c), radius=str(r))
            for i, (c, r) in enumerate([(-5, 1), ("1.5", "0.5"), (3, 0)])
        ]
        for weights in itertools.product([-2, 0, 1], repeat=3):
            if not any(weights):
                continue
            values = [
                sum(x * w for x, w in zip(point, weights))
                for point in itertools.product([-6, -4], [1, 2], [3])
            ]
            for symbol, compare in [
                (">", operator.gt),
                (">=", operator.ge),
                ("<", operator.lt),
                ("<=", operator.le),
            ]:
                limit = min(values) if symbol.startswith(">") else max(values)
                for threshold in [limit - 1, limit, limit + 1]:
                    test = dict(weights=list(map(str, weights)), relation=symbol, threshold=str(threshold))
                    statement, _, _ = bounds.derive(inputs, test, 0, "m")
                    self.assertEqual(statement["kind"] == "bound", all(compare(v, threshold) for v in values))

    def test_exact_inputs(self):
        self.assertEqual(bounds.decimal(bounds.number("-0.0000000000000000001")), "-0.0000000000000000001")
        with self.assertRaises(ValueError):
            bounds.decimal(Fraction(1, 3))
        for changes in [
            dict(weights=["1"]),
            dict(weights=["0", "0"]),
            dict(threshold=4.1),
            dict(threshold="0 := by sorry"),
            dict(factor="-1"),
            dict(relation="="),
            dict(offset="1"),
        ]:
            with self.assertRaises(ValueError):
                bounds.derive(self.spec["inputs"], self.spec["tests"][0] | changes, 0, "m")
        self.spec["inputs"][0]["radius"] = "-1"
        with self.assertRaises(ValueError):
            bounds.generate(self.spec)

    def test_rehashed_inputs_and_prose(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "atlas"
            starter.init(root, example="expansion")
            config = root / "atlas.config.json"
            original = config.read_bytes()
            data = json.loads(original)
            del data["pins"]["bounds"]
            config.write_text(json.dumps(data))
            with self.assertRaisesRegex(ValueError, "Missing bounds pin"):
                validate(root)
            config.write_bytes(original)
            page = root / "read/0-2.html"
            saved = page.read_bytes()
            page.write_bytes(saved.replace(b"4.10", b"4.11"))
            index = root / "read/editions.json"
            editions = index.read_bytes()
            changed = json.loads(editions)
            changed["0-2"]["html"] = hashlib.sha256(page.read_bytes()).hexdigest()
            index.write_text(json.dumps(changed))
            with self.assertRaisesRegex(ValueError, "differs from its inputs"):
                validate(root)
            page.write_bytes(saved)
            index.write_bytes(editions)
            for threshold in ["4.00", "4.11"]:
                self.spec["tests"][0]["threshold"] = threshold
                raw = json.dumps(self.spec).encode()
                (root / "bounds.json").write_bytes(raw)
                data["pins"]["bounds"] = hashlib.sha256(raw).hexdigest()
                config.write_text(json.dumps(data))
                with self.assertRaisesRegex(ValueError, "[Tt]heorem"):
                    validate(root)
