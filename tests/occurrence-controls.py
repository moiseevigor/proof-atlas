"""Lean 4.33.1 controls. A graph rehashed after a literal edit must fail."""

from pathlib import Path
import tempfile
import subprocess

from proof_atlas import starter, project
from proof_atlas.occurrence_types import infer, script
from test_replay import change_literal

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp) / "temperature"
    starter.init(root)
    report = infer(root, 0, ["type", "value"], compile_sources=True)
    assert report["positions"][0]["type"] == "Prop"
    assert report["positions"][1]["type"]
    print("Both roots checked", flush=True)
    change_literal(root)
    project.validate(root, packets=True)
    try:
        infer(root, 0, ["type"], compile_sources=True)
    except ValueError as exc:
        assert "packet field payloads" in str(exc), exc
        print("Rehashed mismatch rejected", flush=True)
    else:
        raise AssertionError("Rehashed mismatch accepted")
    modules = Path(tmp) / "objects"
    starter.init(modules, example="weighing-modules")
    report = infer(modules, 4, ["type", "value"], compile_sources=True)
    assert set(report["modules"]) == {"ErrorModel", "Symmetry", "Loss", "Width", "Balance"}
    print("Local module closure", list(report["modules"]))

    # Probe the same traversal with an ill-typed application constructed in memory.
    work = Path(tmp)
    checker = (
        script("Init").split("run_meta do")[0]
        + """run_meta do
  let bad := mkApp (mkConst `Nat.succ) (mkConst `Bool.true)
  let _ ← visit bad ["arg"] "value" #[]
"""
    )
    (work / "Bad.lean").write_text(checker)
    result = subprocess.run(["lean", "Bad.lean"], cwd=work, text=True, capture_output=True)
    assert result.returncode and "kernel rejected expression" in result.stdout, result.stdout[:500]
    print("Ill-typed application rejected")
