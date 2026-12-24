"""Recompile the full survey against intentionally incomplete and infeasible case lists."""

from copy import deepcopy
import json
from pathlib import Path
import subprocess
import tempfile

from proof_atlas.bridges import compile_bridge
from proof_atlas.starter import init

with tempfile.TemporaryDirectory() as work:
    root = Path(work)
    init(root, example="plots")
    data = json.loads((root / "atlas.config.json").read_bytes())["replayEvidence"]
    bridge = json.loads(data["guide"])["bridge"]
    for change in ("missing", "extra", "odd"):
        plan = deepcopy(bridge["plan"])
        rows = plan["cases"]["rows"]
        body = bridge["body"]
        if change == "missing":
            rows.pop(5)
        elif change == "extra":
            rows.append([19, 11, 21, 0])
        else:
            body = body.replace("changed % 2 = 0", "changed % 2 = 1")
        try:
            compile_bridge(root, plan, body, None, "lean")
        except subprocess.CalledProcessError as e:
            assert "BridgeCheck.lean:" in e.output and (
                "omega" in e.output or "decide" in e.output
            ), e.output[:700]
            print("Rejected", change)
        else:
            raise AssertionError(change)
