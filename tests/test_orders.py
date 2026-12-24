from fractions import Fraction
from itertools import product
import unittest

from proof_atlas.manuscript import Manuscript, generator
from proof_atlas.orders import tables
from proof_atlas.strata import derive
from proof_atlas.tracing import instrument

TABLE = "|Site|A|B|\n|---|---|---|\n|North|{}/2|{}/4|\n|South|{}/5|{}/3|"


class OrderTests(unittest.TestCase):
    def test_comparisons(self):
        for a, b, c, d in product(range(3), repeat=4):
            text = TABLE.format(a, b, c, d)
            x, y = Fraction(a, 2) - Fraction(b, 4), Fraction(c, 5) - Fraction(d, 3)
            for target, values in [
                (0, [x]),
                (1, [y]),
                ("each", [x, y]),
                ("pooled", [Fraction(a + c, 7) - Fraction(b + d, 7)]),
                ("common", [(6 * x + 8 * y) / 14]),
            ]:
                for sign in "<=>":
                    spec = dict(
                        id="reading",
                        strata="table",
                        standardize=True,
                        order_claim=dict(sign=sign, target=target),
                    )
                    fields, source = derive(spec, {"table": dict(excerpt=text)}, 1)
                    matches = all(v == 0 if sign == "=" else v > 0 if sign == ">" else v < 0 for v in values)
                    self.assertEqual(fields["order_result"]["verdict"], "Confirmed" if matches else "Refuted")
                    self.assertEqual("¬" in fields["alignment"][-1]["lean"], not matches)
                    instrument(source, [s["lean"] for s in fields["alignment"]])

    def test_source_discovery(self):
        text = TABLE.format(1, 2, 3, 1)
        source = Manuscript(
            ("Title\n" + text + "\n|malformed|\n\n" + text + "\n\n" + text).replace("\n", "\r\n").encode()
        )
        choices = list(tables(source))
        self.assertEqual([item["at"] for item in choices], [8, 13])
        for item in choices:
            source.locate(item["excerpt"], item["at"])
            self.assertEqual(item["results"][0]["sign"], "=")

    def test_bad_claim(self):
        for sign, target in [(">", True), (">", 2), (">", -1), (">", "common"), ("≤", "pooled")]:
            with self.assertRaises(ValueError):
                derive(
                    dict(id="s", strata="t", order_claim=dict(sign=sign, target=target)),
                    {"t": dict(excerpt=TABLE.format(0, 0, 0, 0))},
                    1,
                )
        with self.assertRaises(ValueError):
            generator(dict(order_claim={}), {})
