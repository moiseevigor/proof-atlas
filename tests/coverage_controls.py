"""Recheck the shipped Lean theorem and reject altered enumeration and bounds."""

import subprocess
import tempfile
from pathlib import Path
from proof_atlas.starter import init

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp) / "data"
    init(root, example="admissions-coverage")
    path = root / "lean/SubsetRates2.lean"
    source = path.read_text()
    subprocess.run(["lean", path.name], cwd=path.parent, check=True)
    for before, after in [
        ("cases.length = 63", "cases.length = 62"),
        ("swap s = true → 2 ≤ full.length", "swap s = true → 3 ≤ full.length"),
        (")).length = 47", ")).length = 46"),
        ("= [[2, 3, 4, 5]]", "= [[1, 3, 4, 5]]"),
        ("cases[59]? = some [2, 3, 4, 5]", "cases[58]? = some [2, 3, 4, 5]"),
    ]:
        assert source.count(before) == 1
        path.write_text(source.replace(before, after))
        run = subprocess.run(["lean", path.name], cwd=path.parent, capture_output=True, text=True)
        assert run.returncode and "decide" in run.stdout and "false" in run.stdout.lower(), run.stdout[:290]
        print("Rejected", after, flush=True)
