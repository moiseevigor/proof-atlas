"""Run native deletion checks and force a failure inside the kernel itself."""

import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from proof_atlas.omissions import CHECKER

with TemporaryDirectory() as folder:
    root = Path(folder)
    (root / "Trial.lean").write_text(
        """
theorem demo (a : Nat) (_h : a > 0) (b : Nat) (he : a = b) : b = a := he.symm
theorem dependent (h : True) : h = h := rfl
"""
    )
    subprocess.run(["lean", "-o", "Trial.olean", "Trial.lean"], check=True, cwd=root)
    code = CHECKER.read_text().replace("-- ATLAS_IMPORTS", "import Trial")
    for decl, pos, script, error in [
        ("demo", 1, code, None),
        ("demo", 3, code, "input still occurs"),
        ("dependent", 0, code, "input still occurs"),
        (
            "demo",
            1,
            code.replace("type, value }", "type, value := mkConst `True.intro }"),
            "kernel rejected omission",
        ),
    ]:
        (root / "Test.lean").write_text(script)
        (root / "omissions.tsv").write_text(f"Trial\t{decl}\t{pos}\n")
        result = subprocess.run(
            ["lean", "Test.lean"],
            env=dict(os.environ, LEAN_PATH=str(root)),
            cwd=root,
            capture_output=True,
            text=True,
            timeout=90,
        )
        if error:
            assert result.returncode and error in result.stdout, result.stdout
        else:
            assert (
                not result.returncode and "a = b → b = a" in (root / "omissions.jsonl").read_text()
            ), result.stdout
        print(decl, pos, error or "accepted")
