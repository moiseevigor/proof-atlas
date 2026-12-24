"""Run independent Lean checks against the packaged frequency audit."""

from pathlib import Path
import subprocess
import sys
import tempfile


def main(root):
    source = (root / "lean/FrequencyAudit1.lean").read_text()
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "Wrong.lean"
        for label, old, new in [
            ("group", "1,Admitted,Male,A,512", "1,Admitted,Female,A,512"),
            ("outcome", "2,Rejected,Male,A,313", "2,Admitted,Male,A,313"),
            ("header", "Gender,Dept,Freq", "Gender,Freq,Dept"),
            ("frequency", "1,Admitted,Male,A,512", "1,Admitted,Male,A,513"),
            ("denominator", "512/825", "512/826"),
            ("record link", "audit 2 2 1 2", "audit 2 2 1 4"),
        ]:
            assert source.count(old) == 1
            path.write_text(source.replace(old, new))
            run = subprocess.run(["lean", path.name], cwd=work, capture_output=True, text=True)
            assert (
                run.returncode and "Tactic `decide` proved" in run.stdout and "is false" in run.stdout
            ), run.stdout[:400]
            print(label, "rejected as false")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
