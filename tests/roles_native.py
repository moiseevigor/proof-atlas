"""Run with the installed wheel and Lean 4.33.1 on PATH."""
from pathlib import Path
from tempfile import TemporaryDirectory

from proof_atlas.lean import compile_theorem
from proof_atlas.roles import checked_roles

with TemporaryDirectory() as tmp:
    path = Path(tmp) / "Parameters.lean"
    path.write_text("""theorem paired (P : Prop) (h : P) (n : Nat) :
    (∀ m : Nat, n = m → P) ∧ (∃ k : Nat, k = n) :=
  And.intro (fun _ _ => h) (Exists.intro n rfl)
""")
    record = compile_theorem(path, "paired", "And.intro", classify_inputs=True)
    rows = checked_roles(record["packet"], record["roles"], None, None)
    assert [r["proposition"] for r in rows] == [False, True, False, False, True]
    assert [r["branch"] for r in rows] == ["", "", "", "L", "L"]
    assert [r["display"] for r in rows] == ["Prop", "P", "Nat", "Nat", "n = m"]
    print([(row["display"], row["proposition"]) for row in rows])
