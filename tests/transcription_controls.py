"""Run against the fictional classroom site with Lean 4.33.1 on PATH."""

from copy import deepcopy
from pathlib import Path
import subprocess
import sys
import tempfile

from proof_atlas.unit_certificate import check_comparison, theorem
from proof_atlas.unit_review import snapshot


def main(site):
    report = check_comparison(site)
    before, after = [snapshot(site / side, "counts") for side in ("before", "after")]
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Rows.lean"
        for label, replacement, valid in [
            ("tab", "| 14 | 101 |\t31 | 8 |", True),
            ("changed digit", "| 14 | 101 | 32 | 8 |", False),
            ("leading zero", "| 14 | 101 | 031 | 8 |", False),
            ("empty cell", "| 14 | 101 | | 8 |", False),
            ("internal space", "| 14 | 101 | 3 1 | 8 |", False),
            ("missing pipe", "| 14 | 101 | 31 | 8 ", False),
        ]:
            changed = deepcopy(before)
            changed["raw_lines"][0] = replacement
            source, _ = theorem(changed, after, report, transcribe=True)
            path.write_text(source)
            run = subprocess.run(["lean", path.name], cwd=tmp, capture_output=True, text=True)
            if valid:
                assert run.returncode == 0, run.stdout[:300]
            else:
                assert (
                    run.returncode and "Tactic `decide` proved" in run.stdout and "is false" in run.stdout
                ), run.stdout[:300]
            print(label, "accepted" if valid else "rejected as false")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
