"""Recompile the checked bounds and try four deliberately false statements."""

from copy import deepcopy
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from proof_atlas.reversals import minimum, theorem
from proof_atlas.strata import parse_table


def compile_check(path, text, failure=None):
    path.write_text(text)
    result = subprocess.run(["lean", path.name], cwd=path.parent, capture_output=True, text=True)
    if failure:
        assert result.returncode and failure in result.stdout, result.stdout[:500]
    else:
        assert not result.returncode, result.stdout[:500]


plan = Path(__file__).resolve().parents[1] / "examples/admissions/reversals.json"
rows = parse_table(json.loads(plan.read_bytes())["statements"][1]["excerpt"])[1]
with TemporaryDirectory() as folder:
    path = Path(folder) / "Control.lean"
    for common, expected in [(False, 260), (True, 9)]:
        key = "common" if common else "pooled"
        data = minimum(rows, common)
        assert data["minimum"] == expected
        source, clauses = theorem([(key, data)], 0)
        compile_check(path, source)
        # One more in the universal bound would deny a feasible reversal.
        wrong = source.replace(f"b11 < {expected} →", f"b11 < {expected+1} →")
        assert wrong != source
        compile_check(path, wrong, "omega")
        # A feasible allocation with one fewer change cannot reverse the order.
        short = deepcopy(data)
        short["minimum"] -= 1
        short["moves"][max(range(12), key=lambda j: short["moves"][j])] -= 1
        compile_check(path, theorem([(key, short)], 0)[0], "is false")
        print(key, "accepted, excessive lower bound and cheaper witness rejected")
    small = [("A", [1, 1, 0, 1]), ("B", [1, 1, 0, 1])]
    compile_check(path, theorem([(k, minimum(small, k == "common")) for k in ("pooled", "common")], 1)[0])
    print("Both comparisons checked across a tie and a multi-cell reversal")

    from proof_atlas.record_reversals import theorem as linked_theorem

    table = dict(
        excerpt="| Dept | L | R |\n| --- | --- | --- |\n| A | 1/1 | 0/1 |\n| B | 1/1 | 0/1 |",
        frequencies=dict(group="Group", outcome="Result", levels=["Yes", "No"], frequency="Count"),
    )
    raw = b"""Dept,Group,Result,Count
B,R,No,1
B,R,Yes,0
A,L,Yes,1
A,L,No,0
A,R,Yes,0
A,R,No,1
B,L,No,0
B,L,Yes,1
"""
    for key in ("pooled", "common"):
        original = linked_theorem([(key, minimum(small, key == "common"))], 2, table, raw)[0]
        compile_check(path, original)
        # Keep the new CSV, printed count and audit consistent but retain the old switch model.
        stale = (
            original.replace("A,L,Yes,1", "A,L,Yes,0")
            .replace("A,L,No,0", "A,L,No,1")
            .replace("A | 1/1", "A | 0/1")
            .replace("verified 0 1 1", "verified 0 0 1")
        )
        for wrong in [stale, original.replace("h0 ≤ 1", "h0 ≤ 2"), original.replace("1 * h0", "2 * h0")]:
            assert wrong != original
            compile_check(path, wrong, "change")
        compile_check(path, original.replace("B,R,No,1", "A,R,No,1"), "is false")
        print(key, "reordered records accepted, stale model, wrong limit, effect and label rejected")
