import json
from pathlib import Path
import tempfile
import unittest

from proof_atlas.manuscript import Manuscript, anchor
from proof_atlas.paired import counts, derive
from proof_atlas.project import validate
from proof_atlas.starter import init


def example(n, a, b):
    text = f"🌱 {n} units, {a} first and {b} second."
    inputs = {}
    start = 0
    for role, value in zip(("total", "first", "second"), (n, a, b)):
        offset = text.index(str(value), start)
        inputs[role] = dict(source="s", offset=offset, digits=str(value))
        start = offset + len(str(value))
    item = dict(id="s", at=1, excerpt=text)
    claim = dict(id="t", rests_on=["s"], paired_counts=inputs, excerpt="Change?")
    return claim, dict(s=item, t=claim)


class PairedTests(unittest.TestCase):
    def test_selected(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            init(root, example="ponds")
            validate(root, packets=True)
            plan = json.loads((root / "annotations.json").read_bytes())
            self.assertIn("87 to 205", plan["statements"][-1]["text"])

    def test_equal_counts_and_unicode(self):
        claim, items = example(18, 18, 18)
        self.assertEqual(counts(claim, items), (18, 18, 18))
        self.assertIn("Exactly 0 changed", derive(claim, items, 1)[0]["text"])
        claim["paired_counts"]["first"] = claim["paired_counts"]["total"]
        with self.assertRaisesRegex(ValueError, "separate"):
            counts(claim, items)

    def test_reject_incomplete_tokens(self):
        for value in ["01", "1%", "1.5", "-1", "1,500", "1/2", "2x"]:
            c, s = example(30, value, 20)
            c["paired_counts"]["first"]["digits"] = "1" if "1" in value else "2"
            with self.subTest(value=value), self.assertRaises(ValueError):
                counts(c, s)
        c, s = example(30, 2, 20)
        source = Manuscript(("x" + s["s"]["excerpt"] + "\nChange?").encode())
        with self.assertRaisesRegex(ValueError, "complete manuscript lines"):
            anchor(dict(sha256=source.sha, statements=list(s.values())), source)

    def test_limits(self):
        for args in [(10, 11, 0), (0, 0, 0), (2**31, 1, 1)]:
            with self.assertRaises(ValueError):
                counts(*example(*args))
        c, s = example(100, 30, 40)
        c["rests_on"] = []
        with self.assertRaises(ValueError):
            counts(c, s)

    def test_all_small_margins(self):
        for n in range(1, 11):
            for a in range(n + 1):
                for b in range(n + 1):
                    fields, _ = derive(*example(n, a, b), 1)
                    possible = [(l, g) for l in range(a + 1) for g in range(n - a + 1) if a - l + g == b]
                    changes = {l + g for l, g in possible}
                    lower, upper = min(changes), max(changes)
                    self.assertEqual(changes, set(range(lower, upper + 1, 2)))
                    self.assertIn(
                        f"{lower} ≤ t ∧ t ≤ {upper} ∧ t % 2 = {lower%2}", fields["alignment"][3]["lean"]
                    )
