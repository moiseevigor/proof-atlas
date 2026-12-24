import unittest
from fractions import Fraction
from itertools import combinations, product
from proof_atlas.separation import nearest, derive
from proof_atlas.tracing import instrument


def verdict(table, spec):
    """Independent literal fraction arithmetic on the proposed table."""
    a, b, c, d = map(sum, zip(*table))
    rates = [Fraction(x, y) - Fraction(z, w) for x, y, z, w in table]
    target = spec["target"]
    if target == "pooled":
        values = [a * d - b * c]
    elif target == "common":
        values = [sum(diff * (row[1] + row[3]) for row, diff in zip(table, rates, strict=True))]
    elif target == "each":
        values = rates
    else:
        values = [rates[target]]
    return all((v < 0 if spec["sign"] == "<" else v > 0 if spec["sign"] == ">" else v == 0) for v in values)


def edits(table):
    for j, row in enumerate(table):
        for k in (0, 2):
            for value in range(row[k + 1] + 1):
                changed = [r.copy() for r in table]
                changed[j][k] = value
                yield abs(value - row[k]), j, k, value, changed


class SeparationTests(unittest.TestCase):
    def test_exact_minima(self):
        for table in [
            [[1, 2, 2, 4], [1, 3, 3, 4]],
            [[0, 2, 3, 3], [0, 2, 2, 3]],
            [[1, 3, 0, 1], [1, 2, 0, 3], [3, 4, 4, 5]],
            [[3, 5, 4, 10], [3, 4, 1, 7], [1, 4, 2, 5]],
        ]:
            specs = [
                dict(target=t, sign=s)
                for t, s in product(["common", "pooled", "each", *range(len(table))], "<=>")
            ]
            rows = [(str(j), r) for j, r in enumerate(table)]
            for a, b in combinations(specs, 2):
                if verdict(table, a) != verdict(table, b):
                    continue
                expected = min(
                    (
                        (d, j, k, v)
                        for d, j, k, v, changed in edits(table)
                        if verdict(changed, a) != verdict(changed, b)
                    ),
                    default=None,
                )
                w = nearest(["Row", "A", "B"], rows, a, b)
                actual = (
                    None
                    if w is None
                    else (w["distance"], int(w["row"]), 0 if w["column"] == "A" else 2, w["new"])
                )
                self.assertEqual(expected, actual, (a, b, table))

    def test_full_range(self):
        spec = dict(
            id="demo",
            separation=dict(
                table="t", author=dict(target="each", sign=">"), reader=dict(target="each", sign="=")
            ),
        )
        text = "|R|A|B|\n|---|---|---|\n|X|0/5|3/4|\n|Y|0/6|4/5|"
        fields, source = derive(spec, {"t": dict(excerpt=text)}, 2)
        self.assertIsNone(fields["separation_result"])
        self.assertEqual(len(fields["alignment"]), 4)
        instrument(source, [item["lean"] for item in fields["alignment"]])
        for sign in [">", "<"]:
            spec["separation"]["reader"]["sign"] = sign
            with self.assertRaisesRegex(ValueError, "distinct readings"):
                derive(spec, {"t": dict(excerpt=text)}, 2)
