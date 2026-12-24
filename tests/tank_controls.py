"""Private examiner verification against the installed weighing edition, Lean 4.33.1."""

from pathlib import Path
import tempfile
import subprocess
import os
from proof_atlas import starter, study
from proof_atlas.bounds import number


def q(text):
    x = number(text)
    return f"({x.numerator}/{x.denominator} : Rat)"


def certificate(plan):
    source = """import Loss

def fits (a b r d z : Rat) : Prop :=
  ∃ x y e f : Rat, x + e = a ∧ y + f = b ∧ x - y = z ∧
    (-r ≤ e ∧ e ≤ r) ∧ (-r ≤ f ∧ f ≤ r) ∧ (-d ≤ f - e ∧ f - e ≤ d)

"""
    for run, task in zip(plan["runs"], plan["tasks"], strict=True):
        record = plan["records"][task["citations"][0]]
        assert record["name"] == run["record"]
        a, b, r, d, low, limit = map(
            q,
            [
                run["before"],
                run["after"],
                record["r"],
                record["d"],
                task["quantity"]["value"],
                run["threshold"],
            ],
        )
        test = "≤" if task["expected"] == "supported" else ">"
        name = "minimum" + record["name"]
        source += f"""theorem {name} :
    fits {a} {b} {r} {d} {low} ∧
    (∀ z, fits {a} {b} {r} {d} z → {low} ≤ z) ∧ {limit} {test} {low} := by
  have limits := fun z => symmetricLoss {a} {b} {r} {d} z (by grind) (by grind)
  have width : min (2 * {r}) {d} = {a} - {b} - {low} := by grind
  refine ⟨(limits _).mpr ?_, ?_, by grind⟩
  · rw [width]
    grind
  · intro z hz
    have h := (limits z).mp hz
    rw [width] at h
    grind
#print axioms {name}
"""
    return source


def main():
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp) / "article"
        starter.init(root, example="weighing-guided")
        work = root / "lean"
        env = dict(os.environ, LEAN_PATH=str(work))
        for module in ("ErrorModel", "Symmetry", "Loss"):
            subprocess.run(["lean", "-o", module + ".olean", module + ".lean"], cwd=work, env=env, check=True)
        plan = study.read_plan("tanks")
        file = work / "TankControls.lean"
        file.write_text(certificate(plan))
        subprocess.run(["lean", file.name], cwd=work, env=env, check=True)
        for field in ("minimum", "verdict"):
            plan = study.read_plan("tanks")
            for task in plan["tasks"]:
                if field == "minimum":
                    task["quantity"]["value"] = "0"
                else:
                    task["expected"] = "supported" if task["expected"] == "unsupported" else "unsupported"
            file.write_text(certificate(plan))
            bad = subprocess.run(["lean", file.name], cwd=work, env=env, text=True, stdout=subprocess.PIPE)
            assert bad.returncode and bad.stdout.count("sorryAx") == 4
            print("Rejected all four changed results for", field)


if __name__ == "__main__":
    main()
