"""Check the answer key by direct table enumeration and Lean specialization."""

import subprocess
from tempfile import TemporaryDirectory
from pathlib import Path
from proof_atlas import study


def check():
    plan = study.read_plan("overlap")
    source = (study.ASSETS.parent / "Replacement.lean").read_text()
    for row, task in zip(plan["runs"], plan["tasks"], strict=True):
        n, a, b, r, g, l = (row[k] for k in "nabrgl")
        valid = {
            q
            for q in range(n + 1)
            for p in range(n - q + 1)
            for z in range(n - q + 1)
            if p + z + l + g == n - q and 0 <= a - p - l <= q and 0 <= b - p - g <= q
        }
        low = int(task["quantity"]["value"])
        high = max(valid)
        assert valid == set(range(low, high + 1))
        assert (r in valid) == (task["expected"] == "supported")
        prop = f"(∃ p z x y : Nat, p+{l}+{g}+z+q={n} ∧ p+{l}+x={a} ∧ p+{g}+y={b} ∧ x≤q ∧ y≤q)"
        source += f"""
theorem test{row['farm']} (q : Nat) : {prop} ↔ {low} ≤ q ∧ q ≤ {high} := by
  rw [SurveyOverlap.joint]
  omega
example : {'' if r in valid else '¬'}{prop.replace('q',str(r))} := by
  rw [test{row['farm']}]
  omega
"""
        print(row["farm"], sorted(valid), task["expected"])
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "Check.lean"
        path.write_text(source)
        subprocess.run(["lean", str(path)], check=True)


if __name__ == "__main__":
    check()
