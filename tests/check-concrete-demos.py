"""Check both example reports against their scientific decision rules."""

from fractions import Fraction
import json
from pathlib import Path
import sys


def cases(site):
    report = json.loads((Path(site) / "comparison.json").read_bytes())
    for side in ("before", "after"):
        assert not report["definitions"][side]["object_mismatches"]
    return report["definitions"]["cases"]


sensors = cases(sys.argv[1])
assert [r["inputs"] for r in sensors] == [["4", "7"], ["5", "7"], ["6", "7"]]
for row in sensors:
    x, y = map(int, row["inputs"])
    for side, floor in [("before", 5), ("after", 6)]:
        assert row[side]["holds"] == (min(x, y) >= floor)
    assert row["changed"] == (min(x, y) == 5)

mass = cases(sys.argv[2])
assert [r["inputs"] for r in mass] == [[n] for n in ("43/100", "11/25", "9/20", "4/5", "81/100")]
for row in mass:
    q = Fraction(row["inputs"][0])
    drift = Fraction(3, 5) - q
    for side, limit in [("before", 15), ("after", 16)]:
        # A feasible first error lies in both individual intervals after shifting the second.
        low = max(Fraction(-1, 5), Fraction(-1, 10) - drift)
        high = min(Fraction(3, 10), Fraction(2, 5) - drift)
        feasible = low <= high and Fraction(-1, 5) <= drift <= Fraction(limit, 100)
        assert row[side]["holds"] == feasible
    assert row["changed"] == (q == Fraction(11, 25))
print("All 16 formal outcomes agree with the independent arithmetic checks")
