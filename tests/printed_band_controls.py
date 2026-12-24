"""Recompile the printed-digit example with mismatched premises and computations."""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from proof_atlas import starter


def main():
    with TemporaryDirectory() as tmp:
        root = Path(tmp) / "article"
        starter.init(root, example="digits")
        good = (root / "lean/Interval1.lean").read_text()
        file = Path(tmp) / "Test.lean"

        def run(source):
            file.write_text(source)
            return subprocess.run(
                ["lean", file.name], cwd=tmp, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True
            )

        controls = """
example : Printed1.parse "-1.50" = some (true,150,100) := by rfl
example : Printed1.parse "0.5" = some (false,5,10) := by rfl
example : Printed1.parse "0.50" = some (false,50,100) := by rfl
example : Printed1.parse "-0" = some (false,0,1) := by rfl
example : Printed1.parse "003" = some (false,3,1) := by rfl
"""
        for invalid in ("", "-", "3.", ".2", "1.2.3", "0e1", "+1", "3 4", "−1"):
            controls += f'example : Printed1.parse "{invalid}" = none := by rfl\n'
        result = run(good + controls)
        assert result.returncode == 0, result.stdout
        for label, old, new in [
            ("trailing zero", '"0.5"', '"0.50"'),
            ("different value", '"67.4"', '"67.6"'),
            ("tie policy", '"0.5" true', '"0.5" false'),
            ("wrong endpoint", "20 * r0 < 10 + 1", "20 * r0 ≤ 10 + 1"),
            ("wrong scale", "200 * c1", "20 * c1"),
        ]:
            assert old in good
            result = run(good.replace(old, new, 1))
            assert result.returncode and "'change' tactic failed" in result.stdout, result.stdout
            print("Rejected", label)


if __name__ == "__main__":
    main()
