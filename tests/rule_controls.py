"""Fresh Lean checks of the generalized question, including counterexample substitutions."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from proof_atlas import rules, starter
from proof_atlas.resolve_grid import resolve


with TemporaryDirectory() as tmp:
    project = Path(tmp)
    starter.init(project, example="tags")
    evidence = json.loads((project / "atlas.config.json").read_bytes())["replayEvidence"]
    grid = json.loads(evidence["guide"])["grid"]
    folder = project / "lean"
    env = dict(os.environ, LEAN_PATH=str(folder))
    subprocess.run(["lean", "-o", "Tags.olean", "Tags.lean"], cwd=folder, env=env, check=True)

    def script(known, required, proof=None):
        request = dict(grid=grid["digest"], known=known, required=required)
        rule = rules.rule(grid, request, resolve(grid, request))
        return rules.source(grid, request, rule, proof)

    def check(code, valid):
        (folder / "results.json").write_text("[]")
        (folder / "Check.lean").write_text("import Tags\nimport Lean\n" + code)
        result = subprocess.run(["lean", "Check.lean"], cwd=folder, env=env, text=True, capture_output=True)
        assert (result.returncode == 0) == valid, result.stdout
        if valid:
            print(json.loads((folder / "results.json").read_text())["statement"])
        else:
            assert "error:" in result.stdout, result.stdout
            print("Rejected",result.stdout.split("error:")[1][:70])

    negative = script([None, 4], [1])
    check(negative, True)
    check(negative.replace("[7, 7, 8]", "[7, 8]"), False)
    check(negative.replace("[7, 7, 8]", "[7, 8, 9]"), False)
    check(script([1,0], []), True)
    check(script([None,4],[0,1]), True)
    check(script([0,None],[]), True)
    check(script([0,None],[], "by sorry"), False)
    check(script([0,None],[], "by unfold atlasQuestion; intro r; exact Nat.zero_le _"), True)
