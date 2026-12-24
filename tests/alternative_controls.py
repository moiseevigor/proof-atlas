"""Run native negative controls using the bundled tag example and Lean 4.33.1."""

import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from proof_atlas.alternatives import compile_alternative
from proof_atlas.starter import init

with TemporaryDirectory() as tmp:
    root = Path(tmp)
    init(root, example="tags")
    attached = json.loads((root / "atlas.config.json").read_bytes())["replayEvidence"]
    check = json.loads(attached["guide"])["alternative"]
    plan = check["plan"]
    for proof, error in [
        ("theorem countNatLabels : True := True.intro", "kernel rejected substitution"),
        (check["body"].split("  induction xs")[0] + "  sorry", "strict reduction"),
        (
            check["body"].split("  induction xs")[0]
            + "  exact List.Nodup.length_le_of_subset unique included",
            "strict reduction",
        ),
    ]:
        try:
            compile_alternative(root, plan, proof, None, "lean")
        except subprocess.CalledProcessError as exc:
            if error not in exc.output:
                raise
        except ValueError as exc:
            if error not in str(exc):
                raise
        else:
            raise AssertionError("Unexpected acceptance")
        print("Rejected", proof.splitlines()[-1].strip())
