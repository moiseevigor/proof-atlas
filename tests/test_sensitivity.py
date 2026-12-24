from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas import sensitivity, starter, strata
from proof_atlas.tracing import instrument


class SensitivityTest(unittest.TestCase):
    def assert_regions(self, rows, i, col):
        roots = [case[1] for case in sensitivity.comparisons(rows, i, col)]
        maximum = rows[i][1][col + 1]
        for n in range(maximum + 1):
            values = [list(row) for _, row in rows]
            values[i][col] = n
            other = 2 - col

            def rates(j):
                return [
                    Fraction(values[i][j], values[i][j + 1]),
                    Fraction(sum(v[j] for v in values), sum(v[j + 1] for v in values)),
                    sum((v[1] + v[3]) * Fraction(v[j], v[j + 1]) for v in values),
                ]

            for x, y, root in zip(rates(col), rates(other), roots, strict=True):
                regions = sensitivity.intervals(root, maximum)
                self.assertEqual([bool(t and t[0] <= n <= t[1]) for t in regions], [x < y, x == y, x > y])

    def test_all_counts(self):
        plan = json.loads(
            (Path(__file__).resolve().parents[1] / "examples/admissions/sensitivity.json").read_bytes()
        )
        _, rows = strata.parse_table(plan["statements"][1]["excerpt"])
        self.assert_regions(rows, 0, 2)

    def test_ties_and_boundaries(self):
        for a, b, c, d in product(range(3), repeat=4):
            rows = [("I", [a, 2, b, 2]), ("II", [c, 2, d, 2])]
            for i, col in product((0, 1), (0, 2)):
                self.assert_regions(rows, i, col)

    def test_cell_mapping(self):
        fields, source = sensitivity.derive(
            dict(id="s", sensitivity=dict(table="t", row="I", group="L")),
            {"t": {"excerpt": "|Row|L|R|\n|---|---|---|\n|I|1/2|1/2|\n|II|0/2|0/2|"}},
            1,
        )
        self.assertEqual(fields["table"]["rows"][0], ["Row I", "0", "1", "2"])
        instrument(source, [item["lean"] for item in fields["alignment"]])
        routes = {item["lean"]: {"type/body": 1} for item in fields["alignment"]}
        self.assertEqual(len(starter.table_routes(fields, routes)), 9)
        for cell in [[0, 2], [True, 1], [1, 2], [4, 1]]:
            fields["alignment"][1]["cell"] = cell
            with self.assertRaises(ValueError):
                starter.table_routes(fields, routes)
        fields["alignment"][1]["cell"] = [1, 1]
        routes[fields["alignment"][1]["lean"]]["type/domain"] = 1
        with self.assertRaisesRegex(ValueError, "one traced"):
            starter.table_routes(fields, routes)

    def test_bundled_ranges(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "example"
            starter.init(out, example="sensitivity")
            claim = json.loads((out / "annotations.json").read_bytes())["statements"][-1]
            self.assertEqual(
                claim["table"]["rows"],
                [
                    ["Dept A", "0–67", "Never", "68–108"],
                    ["All rows combined", "0–108", "Never", "Never"],
                    ["Common weights", "0–66", "Never", "67–108"],
                ],
            )
