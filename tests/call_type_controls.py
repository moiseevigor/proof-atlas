"""Probe the shipped checker with synthetic expressions in a fresh Lean environment."""

from pathlib import Path
import tempfile
import subprocess
from proof_atlas.call_types import CHECKER

prefix = CHECKER.read_text().split("run_meta do")[0]
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "Check.lean"
    for expr, name, error in [
        ("mkApp (mkConst ``Nat.succ) (mkNatLit 2)", "Nat.succ", None),
        ("mkApp (mkConst ``Nat.succ) (mkConst ``Bool.true)", "Nat.succ", "different argument type"),
        ("mkApp (mkConst ``Nat.succ) (mkNatLit 2)", "Nat.pred", "different called constant"),
    ]:
        path.write_text(
            prefix
            + f"""
run_meta do
  let rows ← visit ({expr}) [] ``{name} 1
  unless rows.size == 1 do throwError "missing result"
end AtlasCallTypes
"""
        )
        run = subprocess.run(["lean", path.name], cwd=tmp, capture_output=True, text=True)
        if error:
            assert run.returncode and error in run.stdout, run.stdout
        else:
            assert not run.returncode, run.stdout
        print(error or "valid call accepted")
