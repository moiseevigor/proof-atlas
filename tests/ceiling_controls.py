"""Private examiner check. Reconstruct the model from displayed records and claims."""

from pathlib import Path
import re
import subprocess
import sys
from proof_atlas.study import read_plan


def check(dest):
    plan = read_plan("ceilings")
    script = ""
    for task in plan["tasks"]:
        name, claim = task["claim"].split(" · ")
        records = {}
        for i, item in enumerate(plan["logs"]):
            station, text = item["quote"].split(" · ")
            if station == name:
                value, label = re.fullmatch(r"At most (\d+) (.+)\.", text).groups()
                records[i] = (
                    int(value),
                    {"red events": "r", "blue events": "b", "events in total": "r + b"}[label],
                )
        assert len(records) == 3
        bound = int(re.search(r"(\d+) slots", claim)[1])

        def constraints(indices):
            return " ∧ ".join(f"{records[i][1]} ≤ {records[i][0]}" for i in indices)

        def allowed(r, b, indices):
            return all({"r": r, "b": b, "r + b": r + b}[records[i][1]] <= records[i][0] for i in indices)

        # One beyond the highest limit suffices for finding deletion witnesses.
        size = max(v for v, k in records.values()) + 2
        grid = [(r, b) for r in range(size) for b in range(size)]
        high, x, y = max((2 * r + b, r, b) for r, b in grid if allowed(r, b, records))
        assert high == int(task["quantity"]["value"])
        cited = task["citations"]
        assert len(cited) == 2 and set(cited) < records.keys()
        script += f"""
namespace {name}
def fits (r b : Nat) : Prop := {constraints(records)}
theorem ceiling (r b : Nat) (h : {constraints(cited)}) : 2*r+b ≤ {high} := by omega
theorem attained : fits {x} {y} ∧ 2*{x}+{y} = {high} := by unfold fits; omega
"""
        for i in cited:
            rest = [j for j in records if j != i]
            u, v = next((r, b) for r, b in grid if allowed(r, b, rest) and 2 * r + b > high)
            script += f"""
theorem needRecord{i+1} : ∃ r b : Nat, ({constraints(rest)}) ∧ 2*r+b > {high} := by
  exact ⟨{u},{v},by omega⟩
"""
        if claim.startswith("Every"):
            assert (high <= bound) == (task["expected"] == "supported")
            if high <= bound:
                proof = f"∀ r b, fits r b → 2*r+b ≤ {bound} := by unfold fits; omega"
            else:
                proof = f"¬ (∀ r b, fits r b → 2*r+b ≤ {bound}) := by\n  intro h\n  have := h {x} {y} attained.1\n  omega"
        elif claim.startswith("An allowed"):
            assert task["expected"] == "supported" and high > bound
            proof = f"∃ r b, fits r b ∧ 2*r+b > {bound} := ⟨{x},{y},attained.1,by omega⟩"
        else:
            assert claim.startswith("The detector actually") and task["expected"] == "unsupported"
            # Two compatible single-frame histories disagree on exceedance.
            proof = f"""(∃ r b, fits r b ∧ 2*r+b > {bound}) ∧
    (∃ r b, fits r b ∧ ¬ 2*r+b > {bound}) := by
  exact ⟨⟨{x},{y},attained.1,by omega⟩,⟨0,0,by unfold fits; omega,by omega⟩⟩"""
        script += f"theorem verdict : {proof}\nend {name}\n"
        print(name, high, x, y)
    with dest.open("x") as f:
        f.write(script)
    subprocess.run(["lean", str(dest)], check=True)


if __name__ == "__main__":
    check(Path(sys.argv[1]))
