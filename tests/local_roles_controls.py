"""Compile a trusted, self-contained check for scoped local definitions."""

from pathlib import Path
from tempfile import TemporaryDirectory
from proof_atlas.lean import compile_theorem
from proof_atlas.roles import checked_roles

SOURCE = """theorem localFacts (n : Nat) :
    let m := n + 1
    (let bound := m + 2
     ∀ x : Nat, x ≤ bound → x ≤ bound) ∧
    (∀ p : Prop, p → p) := by
  intro m
  constructor
  · intro bound x h
    exact h
  · intro p h
    exact h
"""


def main():
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "LocalFacts.lean"
        path.write_text(SOURCE)
        result = compile_theorem(path, "localFacts", "And.intro", classify_inputs=True)
        packet = result["packet"]
        rows = checked_roles(packet, result["roles"], None, None)
        assert [r["branch"] for r in rows] == ["", "L", "L", "R", "R"]
        assert [r["proposition"] for r in rows] == [False, False, True, False, True]
        assert [[d["name"] for d in r.get("locals", [])] for r in rows] == [
            [],
            ["m", "bound"],
            ["m", "bound"],
            ["m"],
            ["m"],
        ]
        assert rows[2]["display"] == "x ≤ bound"
        assert rows[2]["locals"][1]["display"] == "m + 2"
        print("Five domains checked. The left definition stays out of the right conjunct.")


if __name__ == "__main__":
    main()
