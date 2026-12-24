"""Small exhaustive controls use final cell counts, independently of the optimizer."""

from fractions import Fraction
from itertools import product
import unittest

from proof_atlas.reversals import minimum


def margin(totals, nums, common):
    if not common:
        return Fraction(sum(nums[::2]), sum(totals[::2])) - Fraction(sum(nums[1::2]), sum(totals[1::2]))
    return sum(
        (totals[i] + totals[i + 1]) * (Fraction(nums[i], totals[i]) - Fraction(nums[i + 1], totals[i + 1]))
        for i in range(0, len(totals), 2)
    )


class ReversalTest(unittest.TestCase):
    def test_all_small_tables(self):
        for totals in [(1, 2, 2, 3), (3, 1, 1, 3), (2, 2, 2, 2)]:
            for common in (False, True):
                choices = {
                    nums: margin(totals, nums, common) for nums in product(*(range(n + 1) for n in totals))
                }
                for before, gap in choices.items():
                    rows = [(str(i), [before[i], totals[i], before[i + 1], totals[i + 1]]) for i in (0, 2)]
                    if not gap:
                        with self.assertRaisesRegex(ValueError, "strict"):
                            minimum(rows, common)
                        continue
                    data = minimum(rows, common)
                    cost = min(
                        sum(abs(a - b) for a, b in zip(before, after))
                        for after, value in choices.items()
                        if gap * value < 0
                    )
                    self.assertEqual(data["minimum"], cost)
                    witness = [
                        n + (-x if i % 2 == data["high"] else x)
                        for i, (n, x) in enumerate(zip(before, data["moves"]))
                    ]
                    self.assertLess(gap * choices[tuple(witness)], 0)

    def test_tie_is_insufficient(self):
        rows = [("A", [1, 1, 0, 1]), ("B", [1, 1, 0, 1])]
        for common in (False, True):
            self.assertEqual(minimum(rows, common)["minimum"], 3)

    def test_record_edition(self):
        from importlib.resources import files
        from zipfile import ZipFile

        with files("proof_atlas").joinpath("reversals.zip").open("rb") as stream, ZipFile(stream) as archive:
            theorem = archive.read("lean/Reversals4.lean").decode()
            page = archive.read("read/0-4.html").decode()
            records = archive.read("datasets/UCBAdmissions.csv").decode().splitlines()
        for row in records:
            self.assertIn(f'"{row}"', theorem)
        self.assertEqual(page.count("data-source-route="), len(records) + 8)
        self.assertEqual(page.count("data-cell-route="), 6)
        for key in ("pooled", "common"):
            self.assertIn(f"h3 ≤ {key}Help 3", theorem)
            self.assertIn(f"{key}Unit 3 * b3", theorem)
            self.assertIn(f"{key}Unit i * {key}Den i", theorem)

    def test_derivation_contract(self):
        from proof_atlas.reversals import derive

        table = dict(excerpt="| Group | L | R |\n| --- | --- | --- |\n| A | 1/1 | 0/1 |\n| B | 1/1 | 0/1 |")
        items = dict(table=table, rates=dict(strata="table", from_records=True))

        def generate(methods):
            return derive(dict(id="new", reversal=dict(comparison="rates", methods=methods)), items, 2)

        for option in (False, 1, None, "true", True):
            with self.assertRaises(ValueError):
                derive(
                    dict(
                        id="new", reversal=dict(comparison="rates", methods=["pooled"], from_records=option)
                    ),
                    items,
                    2,
                )
        fields, source = generate(["pooled"])
        self.assertEqual(fields["table"]["rows"][0][-1], "3")
        self.assertEqual(len(fields["alignment"]), 3)
        self.assertIn("b3 < 3", source)
        for invalid in [[], ["common"], ["pooled", "common"], ["pooled", "pooled"]]:
            with self.assertRaises(ValueError):
                generate(invalid)
        items["rates"]["standardize"] = True
        self.assertEqual(len(generate(["common"])[0]["alignment"]), 3)
        self.assertEqual(len(generate(["pooled", "common"])[0]["alignment"]), 6)
        items["rates"]["from_records"] = False
        with self.assertRaises(ValueError):
            generate(["pooled"])
