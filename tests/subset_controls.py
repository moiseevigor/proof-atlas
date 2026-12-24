"""Recheck the shipped Lean theorem and reject changed CSV data and subset conclusions."""

import subprocess
import tempfile
from pathlib import Path
from proof_atlas.starter import init

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp) / "data"
    init(root, example="admissions-subsets")
    path = root / "lean/SubsetRates2.lean"
    source = path.read_text()
    subprocess.run(["lean", path.name], cwd=path.parent, check=True)
    for before, after in [
        ("1,Admitted,Male,A,512", "1,Admitted,Male,A,513"),
        ("[2, 3, 4, 5] 333", "[1, 3, 4, 5] 333"),
        ("1198 2691 557", "1199 2691 557"),
        ("3873 4300 .gt .lt", "3873 4301 .gt .lt"),
        ("2677 2591 .lt .gt", "2677 2591 .lt .lt"),
    ]:
        assert source.count(before) == 1
        path.write_text(source.replace(before, after))
        run = subprocess.run(["lean", path.name], cwd=path.parent, capture_output=True, text=True)
        assert run.returncode and "decide" in run.stdout and "false" in run.stdout.lower(), run.stdout[:290]
        print("Rejected", after, flush=True)
