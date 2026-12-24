import hashlib
from itertools import combinations, product
import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas import project, starter, units


class UnitCountsTest(unittest.TestCase):
    def test_exact_pairs(self):
        for ids in product(range(3), repeat=5):
            body = "\n".join(f"| {4-i} | {k} |" for i, k in enumerate(ids))
            register = {"excerpt": "| Report | Sample |\n| --- | --- |\n" + body}
            fields, _ = units.derive({"units": "data", "id": "total"}, {"data": register}, 1)
            pairs = sum(a == b for a, b in combinations(ids, 2))
            self.assertEqual(fields["table"]["rows"], [["Report", 5, 0], ["Sample", len(set(ids)), pairs]])

    def test_profiles_include_nonmatches_and_crossed_groups(self):
        for ids in product(range(3), repeat=5):
            rows = [[4 - i, k, i % 2] for i, k in enumerate(ids)]
            _, pairs = units.pair_profiles(["Report", "Sample", "Reader"], rows)
            expected = {(a[0], b[0]): [a[1] == b[1], a[2] == b[2]] for a, b in combinations(sorted(rows), 2)}
            self.assertEqual(len(pairs), 10)
            self.assertEqual({(p["left"], p["right"]): p["matches"] for p in pairs}, expected)

    def test_optional_profiles(self):
        row = {"excerpt": "| Report | Sample |\n| --- | --- |\n| 0 | 1 |"}
        spec = {"id": "total", "units": "data"}
        old, _ = units.derive(spec, {"data": row}, 1)
        self.assertNotIn("pair_profiles", old)
        new, _ = units.derive(dict(spec, pair_index=True), {"data": row}, 1)
        self.assertEqual(new["pair_profiles"], [])
        with self.assertRaisesRegex(ValueError, "boolean"):
            units.derive(dict(spec, pair_index=1), {"data": row}, 1)

    def test_invalid_register(self):
        header = "| Row | Unit |\n| --- | --- |\n"
        for text in ("| 1 | 3 |\n| 1 | 4 |", "| 3 | 04 |", "| 3 | ? |", "| 2 | |", "| 2 | 4 | 5 |"):
            with self.assertRaises(ValueError):
                units.parse_units(header + text)
        plan = {"units": "reg", "id": "total"}
        with self.assertRaisesRegex(ValueError, "Displayed"):
            units.derive(
                plan,
                {
                    "reg": {
                        "excerpt": header + "| 1 | 5 |",
                        "table": {"columns": ["Row", "Unit"], "rows": [[1, 6]]},
                    }
                },
                2,
            )

    def test_packaged_edition(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "article"
            starter.init(root, example="units")
            file = root / "annotations.json"
            plan = json.loads(file.read_bytes())
            self.assertEqual(
                (root / "original/units.md").read_bytes(),
                (Path(__file__).resolve().parents[1] / "examples/units.md").read_bytes(),
            )
            table = plan["statements"][2]["table"]
            self.assertEqual(table["rows"][2], ["Learner", 3, 4])
            table["rows"][2][2] = 3
            file.write_text(json.dumps(plan))
            config = root / "atlas.config.json"
            data = json.loads(config.read_bytes())
            data["pins"]["annotations"] = hashlib.sha256(file.read_bytes()).hexdigest()
            config.write_text(json.dumps(data))
            with self.assertRaisesRegex(ValueError, "Changed units derivation"):
                project.validate(root, packets=True)
