"""Private Lean verification of the gauge key and competing short citations."""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
import tempfile
import subprocess
from proof_atlas.study import read_plan


def rat(value):
    x = Fraction(value)
    return f"({x.numerator} / {x.denominator} : Rat)"


def certificate(plan):
    source = """def withinLimit (x d : Rat) : Prop := -d ≤ x ∧ x ≤ d

"""
    for i, (run, task) in enumerate(zip(plan["runs"], plan["tasks"], strict=True)):
        a, b = run["gauges"]
        constraints = {}
        for j, r in enumerate(plan["records"]):
            if r["gauges"] == [a]:
                expr = "e"
            elif r["gauges"] == [b]:
                expr = "f"
            elif set(r["gauges"]) == {a, b}:
                expr = "(e-f)"
            else:
                continue
            constraints[j] = f'withinLimit {expr} {rat(r["limit"])}'

        def conditions(keys):
            return " ∧ ".join(constraints[j] for j in keys) or "True"

        cited = task["citations"]
        bound = rat(task["quantity"]["value"])
        proposed = rat(run["proposed"])
        full = conditions(constraints)
        chosen = conditions(cited)
        verdict = "≤" if task["expected"] == "supported" else ">"
        # The witnesses are independent of the Python key.
        e, f = [("0.02", "-0.01"), ("0.11", "-0.04"), ("0.03", "-0.02"), ("0.06", "-0.09")][i]
        source += f"""theorem gauge{i} :
    (0 : Rat) ≤ {proposed} ∧
    (∀ e f : Rat, {chosen} → withinLimit (e-f) {bound}) ∧
    (∃ e f : Rat, ({full}) ∧ e-f = {bound}) ∧
    {bound} {verdict} {proposed} := by
  refine ⟨by grind, ?_, ⟨{rat(e)}, {rat(f)}, ?_⟩, by grind⟩
  · intro e f h
    unfold withinLimit at *
    grind
  · unfold withinLimit
    grind
#print axioms gauge{i}
"""
        alternatives = [
            keys
            for n in range(len(cited) + 1)
            for keys in combinations(constraints, n)
            if set(keys) != set(cited)
        ]
        for j, keys in enumerate(alternatives):
            # Any retained pair record here permits 0.2 mm. Keep a retained individual error zero.
            x, y = ("0", "-0.2") if keys and plan["records"][keys[0]]["gauges"] == [a] else ("0.2", "0")
            source += f"""theorem alternative{i}_{j} :
    ∃ e f : Rat, ({conditions(keys)}) ∧ ¬ withinLimit (e-f) {bound} := by
  refine ⟨{rat(x)}, {rat(y)}, ?_⟩
  unfold withinLimit
  grind
#print axioms alternative{i}_{j}
"""
    return source


def main():
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / "GaugeControls.lean"
        for change in ("original", "maximum", "verdict", "passages"):
            plan = read_plan("gauges")
            for task in plan["tasks"]:
                if change == "maximum":
                    task["quantity"]["value"] = "0"
                if change == "verdict":
                    task["expected"] = "unsupported" if task["expected"] == "supported" else "supported"
                if change == "passages":
                    task["citations"] = []
            file.write_text(certificate(plan))
            run = subprocess.run(["lean", file.name], cwd=tmp, capture_output=True, text=True)
            if change == "original":
                assert not run.returncode and "sorryAx" not in run.stdout, run.stdout[:1100]
                print(run.stdout, flush=True)
            else:
                assert run.returncode and run.stdout.count("sorryAx") == 4, run.stdout[:700]
                print("All four changes rejected for", change, flush=True)


if __name__ == "__main__":
    main()
