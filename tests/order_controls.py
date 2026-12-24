"""Run beside the browser-generated plan and its compiled data/ directory."""

import json
from pathlib import Path
import subprocess

from proof_atlas.strata import derive


def check(source, valid):
    result = subprocess.run(["lean", "--stdin"], input=source, text=True, capture_output=True, timeout=60)
    assert (result.returncode == 0) == valid, result.stdout + result.stderr
    if not valid:
        assert "false" in result.stdout, result.stdout


paper = json.loads(Path("plan.json").read_bytes())
items = {s["id"]: s for s in paper["statements"]}
for i, s in enumerate(paper["statements"][1:], 1):
    fields, source = derive(s, items, i)
    assert Path(f"data/lean/Strata{i}.lean").read_text().startswith(source)
    entry = fields["alignment"][-1]
    assert entry["order_check"]
    span = entry["lean"]
    check(source, True)
    check(source.replace(span, f"(¬ {span})"), False)
print("All three theorems accepted. Lean rejected each opposite verdict.")
