"""Recompile the private examiner key and trace the lower bounds and witnesses."""

from pathlib import Path
from proof_atlas.bounds import literal, number
from proof_atlas.lean import compile_theorem
from proof_atlas.study import read_plan

tasks = read_plan("transfer")["tasks"]
assert [t["expected"] for t in tasks] == ["supported", "unsupported", "unsupported", "supported"]
a, b, c, d = [literal(number(t["quantity"]["value"])) for t in tasks]
record = compile_theorem(
    Path(__file__).with_name("ScaleTransfer.lean"),
    "scaleTransfer",
    "Exists.intro",
    spans=[
        f"{a} ≤ x - y",
        f"x - y = {a}",
        f"{b} ≤ x - y",
        f"x - y = {b}",
        f"{c} ≤ x - y",
        f"x - y = {c}",
        f"x - y = {d}",
        f"u - v = {d}",
    ],
)
print(record["version"], record["axioms"], len(record["packet"]["trace"]["spans"]))
