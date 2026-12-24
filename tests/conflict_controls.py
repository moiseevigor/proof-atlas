"""Reject wrong conflict, deletion witness and incomplete minimum release results in Lean."""
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from proof_atlas import starter
from proof_atlas.resolve_grid import proof, resolve


with TemporaryDirectory() as tmp:
    root = Path(tmp)
    starter.init(root, example="tags")
    evidence = json.loads((root / "atlas.config.json").read_bytes())["replayEvidence"]
    grid = json.loads(evidence["guide"])["grid"]
    request = dict(grid=grid["digest"], known=[3, 2], required=[0, 1])
    script = proof(grid, request, resolve(grid, request))
    folder = root / "lean"
    env = dict(os.environ, LEAN_PATH=str(folder))
    subprocess.run(["lean", "-o", "Tags.olean", "Tags.lean"], cwd=folder, env=env, check=True)
    for old, new in [
        ("[0, 1] [0, 2] =", "[0, 1] [0, 1] ="),
        ("[some 0, some 21]", "[some 0, some 0]"),
        ("[(2, [0]), (16, [0])]", "[(2, [0])]"),
    ]:
        assert script.count(old) == 1
        (folder / "Wrong.lean").write_text(script.replace(old, new))
        result = subprocess.run(["lean", "Wrong.lean"], cwd=folder, env=env, text=True, capture_output=True)
        assert result.returncode and "Tactic `decide` proved that the proposition" in result.stdout, result.stdout
        print("Rejected", new)

    request = dict(grid=grid["digest"], known=[None, 4], required=[1])
    script = proof(grid, request, resolve(grid, request))
    for old, new in [
        ("[1] [0] true =", "[1] [] true ="),
        ("[some 7]", "[some 0]"),
        ("[0] := by decide +kernel", "[] := by decide +kernel"),
    ]:
        assert script.count(old) == 1
        (folder / "Wrong.lean").write_text(script.replace(old, new))
        result = subprocess.run(["lean", "Wrong.lean"], cwd=folder, env=env, text=True, capture_output=True)
        assert result.returncode and "Tactic `decide` proved that the proposition" in result.stdout, result.stdout
        print("Rejected", new)
