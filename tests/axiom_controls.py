"""Run against the fresh overlap source replay in the current directory."""

from copy import deepcopy
from pathlib import Path
import json
from proof_atlas.replay import checked_report
from proof_atlas.project import validate
from proof_atlas.attachment import unpack

root = Path("article")
manifest, _, _ = unpack(json.loads((root / "atlas.config.json").read_bytes()), validate(root, packets=True))
report = json.loads(Path("fresh.json").read_text())
checked_report(root, manifest, report)
for key, value in [("paths_sha256", "0" * 64), ("names", ["absent"]), ("axioms", ["sorryAx"])]:
    edited = deepcopy(report)
    record = edited["results"][0]["axiom_routes"]
    target = record if key == "paths_sha256" else record["groups"][0]
    target[key] = value
    try:
        checked_report(root, manifest, edited)
    except ValueError:
        continue
    raise AssertionError(key)
print("Rejected altered name, position and dependency")
