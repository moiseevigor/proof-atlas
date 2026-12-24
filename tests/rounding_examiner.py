"""Reconstruct the neighboring displays from the public questions. Check both in Lean."""

from fractions import Fraction
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from proof_atlas.study import read_plan, ASSETS


def check():
    plan = read_plan("rounding")
    with ZipFile(ASSETS.parent / "nearest.zip") as archive:
        source = archive.read("lean/Interval0.lean").decode()
    for task in plan["tasks"]:
        name, proposal = re.fullmatch(r"(\w+) · The display may show ([-.\d]+) mm\.", task["claim"]).groups()
        logs = {
            i: t["quote"].split(" · ")[1]
            for i, t in enumerate(plan["logs"])
            if t["quote"].startswith(name + " · ")
        }
        assert sorted(logs) == task["citations"]
        reading, display = sorted(logs.values())
        x = Fraction(reading.split()[2])
        step = Fraction(display.split()[1])
        even = display.endswith("even last digit.")
        assert even or display.endswith("either neighbor.")
        scale = step.denominator
        k = int(x * scale)
        allowed = []
        for point in sorted([k, k + (-1 if x < 0 else 1)]):
            sign = "-" if point < 0 else ""
            digits = str(abs(point)).zfill(len(str(scale)))
            label = sign + digits[: 1 - len(str(scale))] + "." + digits[1 - len(str(scale)) :]
            distance = abs(x - point * step)
            ok = 2 * distance < step or (2 * distance == step and (not even or point % 2 == 0))
            if ok:
                allowed.append(label)
            parsed = f"some ({str(point<0).lower()},{abs(point)},{scale})"
            source += f"""
example : {'' if ok else '¬ '}Printed.reported "{label}" {str(even).lower()} false ({x.numerator}/{x.denominator} : Rat) := by
  rw [← reportingRule]
  simp [Printed.band, show Printed.parse "{label}" = {parsed} by rfl] <;> decide +kernel
"""
        assert (proposal in allowed) == (task["expected"] == "supported")
        assert max(map(Fraction, allowed)) == Fraction(task["quantity"]["value"])
    with TemporaryDirectory() as folder:
        Path(folder, "Examiner.lean").write_text(source)
        subprocess.run(["lean", "Examiner.lean"], cwd=folder, check=True)
    print("Both neighbors checked for each of four examiner cases")


if __name__ == "__main__":
    check()
