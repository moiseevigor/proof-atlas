"""Private answer checks. Only run with the trusted bundled sensitivity example."""

import json
from pathlib import Path
import subprocess
import tempfile
from proof_atlas import starter, study
from proof_atlas.sensitivity import derive


def source_for_key(root):
    statements = json.loads((root / "annotations.json").read_bytes())["statements"]
    fields, source = derive(statements[4], {s["id"]: s for s in statements}, 4)
    name = fields["formal"]["name"]
    assert (root / "lean/Sensitivity4.lean").read_text() == source + f"\n#print axioms {name}\n"
    definitions = source[source.index("    let withinA") : source.index("    (withinA <")]
    pooled = "\n".join(line for line in definitions.splitlines() if "let pooled" in line)
    definitions = definitions.replace(pooled + "\n", "")
    values = [t["quantity"]["value"] for t in study.read_plan("sensitivity")["tasks"]]
    if not all(v.isascii() and v.isdigit() for v in values):
        raise ValueError("Expected natural-number keys")
    remaining, fewest, count, denominator = values
    return (
        source
        + f"""
theorem reclassification (k : Nat) (hk : k ≤ 89) :
    let n := 89 - k
{definitions}    (k = 22 → n = {remaining} ∧ withinA < withinB ∧ weightedA > weightedB) ∧
    (weightedA ≤ weightedB ↔ {fewest} ≤ k) := by
  have limits := {name} (89 - k) (by omega)
  dsimp only at limits ⊢
  rcases limits with ⟨hl, _, _, _, _, _, hw, _, hh⟩
  constructor
  · intro h
    exact ⟨by omega, hl.mpr (by omega), hh.mpr (by omega)⟩
  · constructor
    · intro h
      apply Classical.byContradiction
      intro ht
      exact Nat.not_lt_of_ge h (hh.mpr (by omega))
    · intro h
      exact Nat.le_of_lt (hw.mpr (by omega))

theorem allCounts (n : Nat) (hn : n ≤ 108) :
{pooled}
    pooledA < pooledB ∧ (List.range (108 + 1)).length = {count} := by
  have limits := {name} n hn
  dsimp only at limits ⊢
  exact ⟨limits.2.2.2.1.mpr trivial, by decide⟩

theorem removal : (108 : Nat) - 22 = {denominator} ∧ (108 : Nat) - 22 ≠ 108 := by decide
#print axioms reclassification
#print axioms allCounts
#print axioms removal
"""
    )


with tempfile.TemporaryDirectory() as work:
    root = Path(work) / "data"
    starter.init(root, example="sensitivity")
    path = Path(work) / "StudyKey.lean"
    path.write_text(source_for_key(root))
    result = subprocess.run(["lean", path.name], cwd=work, capture_output=True, text=True)
    print(result.stdout)
    if result.returncode or "sorryAx" in result.stdout or "warning:" in result.stdout:
        raise SystemExit(result.stderr or "Key replay failed")
