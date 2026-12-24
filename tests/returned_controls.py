"""Exercise the actual Lean checker with different goals, an overapplication and wrong routes."""

import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from proof_atlas.returned import CHECKER

with TemporaryDirectory() as folder:
    root = Path(folder)
    (root / "Trial.lean").write_text(
        """
theorem same (n : Nat) : n = n := rfl
theorem different (n : Nat) : n ≤ n := Nat.le_refl n
theorem returned : ∀ n : Nat, n = n := same
"""
    )
    subprocess.run(["lean", "-o", "Trial.olean", "Trial.lean"], check=True, cwd=root)
    code = CHECKER.read_text().replace("-- ATLAS_IMPORTS", "import Trial")
    for route, count, script, error in [
        ("value", 1, code, None),
        ("value", 2, code, "missing quantified input"),
        ("value/body", 1, code, "missing proof binder"),
        (
            "value",
            1,
            code.replace("visit info.type info.value", "visit (← getConstInfo `different).type info.value"),
            "different returned type",
        ),
    ]:
        (root / "Test.lean").write_text(script)
        (root / "returned.tsv").write_text(f"Trial\treturned\t{route}\t{count}\n")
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
            assert not result.returncode and "n = n" in (root / "returned.jsonl").read_text(), result.stdout
        print(route, count, error or "accepted")
