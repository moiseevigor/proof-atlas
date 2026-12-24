"""Run directly with the wheel and Lean 4.33.1 on PATH."""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from proof_atlas.concrete_cases import check, parse_cases

with TemporaryDirectory() as tmp:
    root = Path(tmp)
    (root / "Tests.lean").write_text(
        """
theorem ok (x : Rat) : x ≤ 0 ↔ x ≤ 0 := Iff.rfl
theorem natural (x : Nat) : x ≤ 1 ↔ x ≤ 1 := Iff.rfl
theorem unrelated (x : Nat) : x = x := rfl
axiom extra (x : Nat) : x ≤ 0 ↔ x ≤ 0
theorem assumes (x : Nat) : x ≤ 0 ↔ x ≤ 0 := extra x
"""
    )
    subprocess.run(["lean", "-o", "Tests.olean", "Tests.lean"], check=True, cwd=root)

    def evaluate(name, rows):
        return check(root, root, dict(module="Tests", name=name), [], parse_cases(rows), "lean")

    assert [r["holds"] for r in evaluate("ok", ["-1/3", "0", "1/3"])] == [True, True, False]
    for name, row, error in [
        ("assumes", "1", "unexpected axiom"),
        ("natural", "-1", "compatible input"),
        ("natural", "1/2", "compatible input"),
        ("natural", "1,0", "another explicit numeric parameter"),
        ("unrelated", "1", "closed equivalence"),
    ]:
        try:
            evaluate(name, [row])
        except subprocess.CalledProcessError as e:
            assert error in e.output.decode(), e.output
        else:
            raise AssertionError((name, row))
    print("Three rational decisions and five refusal controls passed")
