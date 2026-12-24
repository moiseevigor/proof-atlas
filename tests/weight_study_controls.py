"""Private examiner arithmetic for the pinned weights plan. Only compile a trusted local edition."""

from fractions import Fraction
from pathlib import Path
import subprocess
import sys
import tempfile

from proof_atlas import study


def examiner_source(root, plan):
    study.prepare(root, plan, "worked")
    source = (root / "lean/RecordRates2.lean").read_text()
    original, end = source.split(" := by\n  decide\n")
    assert end == "\n#print axioms recordRates2\n"
    original = original.replace(
        "theorem recordRates2 :", "set_option synthInstance.maxSize 1024 in\ntheorem examinerTransfer :"
    )
    keys = [100 * Fraction(t["quantity"]["value"]) for t in plan["tasks"][:3]]
    assert all(v.denominator == 1 for v in keys)
    return (
        original
        + f""" ∧
    (let a := readCell 1
     let quarter := (a.1, 4*a.2)
     let combined := (a.1 * (weights[0]?.getD 0), a.2 * weights.sum)
     let half := fun (i j : Nat) =>
       let x := readCell i
       let y := readCell j
       (x.1*y.2 + y.1*x.2, 2*x.2*y.2)
     let greater := fun (x y : Nat × Nat) => decide ((cross x y).1 > (cross x y).2)
     greater quarter combined = true ∧ hundredths quarter = {keys[0]} ∧
     greater (half 3 9) (half 2 8) = true ∧ hundredths (half 3 9) = {keys[1]} ∧
     greater (half 4 8) (half 5 9) = true ∧ hundredths (half 4 8) = {keys[2]}) := by
  decide

#print axioms examinerTransfer
"""
    )


def main(root):
    plan = study.read_plan("weights")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Examiner.lean"
        path.write_text(examiner_source(root, plan))
        subprocess.run(["lean", path.name], cwd=tmp, check=True)
        plan["tasks"][1]["quantity"]["value"] = "45.95"
        path.write_text(examiner_source(root, plan))
        result = subprocess.run(["lean", path.name], cwd=tmp, capture_output=True, text=True)
        assert (
            result.returncode and "Tactic `decide` proved" in result.stdout and "is false" in result.stdout
        ), result.stdout[:500]
        print("Incorrect B and E mean rejected")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
