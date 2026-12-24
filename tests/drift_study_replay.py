"""Recheck the private arithmetic key against a separate Lean statement."""

from pathlib import Path
from proof_atlas.bounds import literal, number
from proof_atlas.lean import compile_theorem
from proof_atlas.study import read_plan

a, b, c, d = [literal(number(t["quantity"]["value"])) for t in read_plan("drift")["tasks"]]
record = compile_theorem(
    Path(__file__).with_name("DriftStudy.lean"),
    "stabilityAnswers",
    "Exists.intro",
    spans=[f"f - e = {a}", f"y = {b}", f"{c} ≤ y - x", f"y - x = {c}", f"y - x = {d}"],
)
print(record["version"], record["axioms"], record["packet"]["trace"]["spans"])
