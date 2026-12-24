"""Reject failures where the chosen hypothesis holds, a second fails, or the conclusion holds."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from proof_atlas import starter, counterexamples

with TemporaryDirectory() as tmp:
    root = Path(tmp)
    starter.init(root, example="tags")
    ev = json.loads((root / "atlas.config.json").read_bytes())["replayEvidence"]
    case = json.loads(ev["guide"])["counterexamples"]["cases"][0]
    for observed, registry in [("[7]", "[7]"), ("[7,7]", "[8]"), ("[7,7]", "[7,7]")]:
        candidate = dict(case, values=dict(observed=observed, registry=registry))
        try:
            counterexamples.compile_cases(root, [candidate], None, "lean")
        except subprocess.CalledProcessError as exc:
            if "unsolved goals" not in exc.output and "simp made no progress" not in exc.output:
                raise RuntimeError(exc.output) from exc
            print("Rejected", observed, registry)
        else:
            raise AssertionError("Invalid counterexample accepted")
