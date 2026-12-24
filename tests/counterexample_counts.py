"""Independently check SE(2) case values and the arithmetic in the editorial notes."""

from itertools import product
import json
from pathlib import Path


def check(values):
    cutoff = values["cutoff"]
    odd = values["maxwell"]
    weighted = "base" in values
    seam = values["below"] + values["equal"] if weighted else values["seam"]
    hypotheses = dict(
        hs=len(seam) == len(set(seam)),
        hm=len(odd) == len(set(odd)),
        bounds=all(0 < n and 2 * n < cutoff for n in seam),
        oddBound=all(2 * n + 1 < cutoff for n in odd),
        pos=cutoff > 0,
    )
    if weighted:
        hypotheses["hbase"] = values["base"] <= 1
        left = values["base"] + 2 * len(values["below"]) + len(values["equal"]) + 2 * len(odd)
        right = max(0, 2 * cutoff - 1)
    else:
        left, right = 1 + len(seam) + len(odd), cutoff
    return [k for k, v in hypotheses.items() if not v], left, right


def run():
    path = Path(__file__).resolve().parents[1] / "examples/counterexamples/se2.json"
    cases = json.loads(path.read_bytes())
    actual = set()
    for case in cases:
        values = {k: json.loads(v) for k, v in case["values"].items()}
        failed, left, right = check(values)
        assert failed == [case["drop"]] and left > right
        assert f"{left} ≤ {right}." in case["explanation"]
        actual.add(("base" in values, case["drop"]))
    assert len(actual) == len(cases) == 11
    # Look for each independent failure without using the authored assignments.
    lists = [list(v) for size in range(4) for v in product(range(2), repeat=size)]
    seen = set()
    count = 0
    for cutoff, odd, seam in product(range(4), lists, lists):
        basic = dict(cutoff=cutoff, maxwell=odd)
        for values in [dict(basic, seam=seam)] + [
            dict(basic, base=b, below=seam, equal=equal) for b, equal in product(range(3), lists)
        ]:
            count += 1
            failed, left, right = check(values)
            if not failed:
                assert left <= right
            if len(failed) == 1 and left > right:
                seen.add(("base" in values, failed[0]))
    assert seen == actual
    print(count, "assignments,", len(seen), "single-hypothesis failure patterns")


if __name__ == "__main__":
    run()
