"""Private answer key. Enumerate both sets and compile the exact maxima in Lean."""

from pathlib import Path
import subprocess
import sys
from proof_atlas import study
from proof_atlas.menu_study import maximum


def check(path):
    plan = study.read_plan("menu")
    source = ""
    for row, task in zip(plan["runs"], plan["tasks"], strict=True):
        name = row["lab"]
        a, b, m, cap, t = (row[k] for k in ("a", "b", "minutes", "cap", "threshold"))
        feasible = f"x ≤ {a} ∧ y ≤ {b} ∧ 2*x + y ≤ {m}"
        pairs = [(x, y) for x in range(a + 1) for y in range(b + 1) if 2 * x + y <= m]
        preview = [(x, y) for x, y in pairs if max(x, y) <= cap]
        assert int(task["quantity"]["value"]) == max(map(sum, preview))
        for kind, allowed, domain, witness in [
            ("Full", pairs, feasible, maximum(a, b, m)),
            (
                "Preview",
                preview,
                feasible + f" ∧ x ≤ {cap} ∧ y ≤ {cap}",
                maximum(min(a, cap), min(b, cap), m),
            ),
        ]:
            n = max(map(sum, allowed))
            x, y = witness
            assert witness in allowed and x + y == n
            source += f"""
theorem {name}{kind} :
    (∀ x y : Nat, {domain} → x + y ≤ {n}) ∧
    (∃ x y : Nat, ({domain}) ∧ x + y = {n}) := by
  constructor
  · intro x y h
    omega
  · exact ⟨{x}, {y}, by decide⟩
"""
            print(name, kind, n, witness)
        claim = (
            f"∃ x y : Nat, ({feasible}) ∧ x + y > {t}"
            if row["above"]
            else f"∀ x y : Nat, {feasible} → x + y ≤ {t}"
        )
        neg = "" if task["expected"] == "supported" else "¬"
        x, y = maximum(a, b, m)
        if row["above"]:
            proof = "rintro ⟨x, y, h, hgt⟩; omega" if neg else f"exact ⟨{x}, {y}, by decide⟩"
        else:
            proof = f"intro h; have := h {x} {y} (by decide); omega" if neg else "intro x y h; omega"
        source += f"theorem {name}Verdict : {neg}({claim}) := by {proof}\n"
    with path.open("x") as f:
        f.write(source)
    subprocess.run(["lean", str(path)], check=True)


if __name__ == "__main__":
    check(Path(sys.argv[1]))
