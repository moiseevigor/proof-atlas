"""Independent fixed-denominator examiner checks, without the separation generator."""

import subprocess

from proof_atlas.study import read_plan

plan = read_plan("habitats")
cases = [
    ("Juniper", [8, 7, 9, 6], "a > b ∧ c > d", "a > b", [8, 7, 6, 6], 3, 1),
    ("Ash", [2, 6, 3, 5], "a < b ∧ c < d", "c < d", [6, 6, 3, 5], 3, 0),
    ("Lime", [4, 5, 3, 7], "a > b ∧ c > d", "a > b", [6, 5, 3, 7], 1, 0),
    ("Birch", [7, 6, 8, 5], "a > b ∧ c > d", "a + c > b + d", [6, 6, 8, 5], 1, 0),
]
for i, (lab, old, left, right, witness, budget, tray) in enumerate(cases):
    task = plan["tasks"][i]
    run = plan["runs"][i]
    assert [lab, budget, [[old[0], 10, old[1], 10], [old[2], 10, old[3], 10]]] == [
        run[k] for k in ("lab", "budget", "counts")
    ]
    assert (run["sign"], run["other"]) == [(">", 0), ("<", 1), (">", 0), (">", "pooled")][i]
    assert task["citations"] == [2 * i + tray]
    m = int(task["quantity"]["value"])
    assert (task["expected"] == "supported") == (m <= budget)

    def fixed(j):
        return " ∧ ".join(f"{x} = {old[k]}" for k, x in enumerate("abcd") if k != j)

    changed = " ∨ ".join(f"({fixed(j)})" for j in range(4))
    distance = " + ".join(f"({x} - {n} + ({n} - {x}))" for x, n in zip("abcd", old))
    untouched = " ∧ ".join(f"{x} = {old[k]}" for k, x in enumerate("abcd") if k // 2 != tray)
    source = f"""
example : ({m} : Nat) {"≤" if task["expected"] == "supported" else ">"} {budget} := by decide
def separates (a b c d : Nat) : Prop :=
  a ≤ 10 ∧ b ≤ 10 ∧ c ≤ 10 ∧ d ≤ 10 ∧ ({changed}) ∧ ¬ (({left}) ↔ ({right}))
def cost (a b c d : Nat) := {distance}
example : separates {' '.join(map(str,witness))} ∧ cost {' '.join(map(str,witness))} = {m} := by
  unfold separates cost
  omega
example (a b c d : Nat) (h : separates a b c d) :
    {m} ≤ cost a b c d ∧ (cost a b c d = {m} → {untouched}) := by
  unfold separates at h
  unfold cost
  omega
"""
    for test, valid in [
        (source, True),
        (source.replace(f"{m} ≤ cost", f"{m+1} ≤ cost"), False),
        (source.replace(left, right), False),
    ]:
        result = subprocess.run(["lean", "--stdin"], text=True, input=test, capture_output=True, timeout=60)
        assert (result.returncode == 0) == valid and (valid or "omega" in result.stdout), result.stdout
    print(lab, m, tray)
