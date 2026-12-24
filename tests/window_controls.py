"""Private check of proposed exposures, all integer starts and decisive records."""

from pathlib import Path
import subprocess
import sys
from proof_atlas.study import read_plan


def check(path):
    plan = read_plan("windows")
    script = ""
    for row, task in zip(plan["runs"], plan["tasks"], strict=True):
        name = row["station"]
        duration, start = row["duration"], row["start"]
        # Read the same intervals the participant sees, independently of the answer calculation.
        intervals = {}
        for i, p in enumerate(plan["logs"]):
            if p["quote"].startswith(name + " · "):
                a, b = p["quote"].split("minute ")[1].rstrip(".").split(" to ")
                intervals[i] = int(a), int(b)
        assert len(intervals) == 3

        def possible(t):
            return all(a <= t and t + duration <= b for a, b in intervals.values())

        starts = [t for t in range(max(b for a, b in intervals.values()) + 1) if possible(t)]
        assert len(starts) == int(task["quantity"]["value"])
        assert possible(start) == (task["expected"] == "supported")
        left = max(intervals, key=lambda i: intervals[i][0])
        right = min(intervals, key=lambda i: intervals[i][1])
        assert sorted([left, right]) == task["citations"]
        limits = " ∧ ".join(f"({a} ≤ t ∧ t + {duration} ≤ {b})" for a, b in intervals.values())
        proposed = "" if possible(start) else "¬ "
        script += f"""
def fits{name} (t : Int) : Prop := {limits}
theorem starts{name} (t : Int) : fits{name} t ↔ t ∈ ({starts} : List Int) := by
  simp [fits{name}] <;> omega
theorem verdict{name} : {proposed}fits{name} {start} := by
  unfold fits{name}
  omega
theorem count{name} : ({starts} : List Int).Nodup ∧ ({starts} : List Int).length = {len(starts)} := by decide
theorem bounds{name} (t : Int) : fits{name} t ↔
    {intervals[left][0]} ≤ t ∧ t + {duration} ≤ {intervals[right][1]} := by
  unfold fits{name}
  omega
"""

        def constraints(indices):
            return " ∧ ".join(
                f"({intervals[i][0]} ≤ t ∧ t + {duration} ≤ {intervals[i][1]})" for i in indices
            )

        script += f"""
theorem sufficient{name} (t : Int) :
    fits{name} t ↔ {constraints(task["citations"])} := by
  unfold fits{name}
  omega
"""
        for missing in task["citations"]:
            rest = [i for i in intervals if i != missing]
            witness = next(
                t
                for t in range(max(b for _, b in intervals.values()) + 1)
                if not possible(t)
                and all(intervals[i][0] <= t and t + duration <= intervals[i][1] for i in rest)
            )
            script += f"""
theorem need{name}Record{missing+1} :
    ∃ t : Int, ({constraints(rest)}) ∧ ¬ fits{name} t := by
  refine ⟨{witness}, ?_⟩
  unfold fits{name}
  omega
"""
        print(name, starts, possible(start), left + 1, right + 1)
    with path.open("x") as f:
        f.write(script)
    subprocess.run(["lean", str(path)], check=True)


if __name__ == "__main__":
    check(Path(sys.argv[1]))
