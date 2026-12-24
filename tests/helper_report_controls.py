"""Run on the unbundled weighing-modules edition and a fresh --explain-helpers report."""

from copy import deepcopy
import json
from pathlib import Path
import sys

from proof_atlas import project, replay

root, path = map(Path, sys.argv[1:])
manifest = project.validate(root)
original = json.loads(path.read_bytes())
replay.checked_report(root, manifest, original)
row = next(r for r in original["results"] if r["name"] == "dryingLoss")
i = next(i for i, h in enumerate(row["helpers"]) if h["name"] == "widthLimit")
detail = row["helper_details"][i]
assert detail["source"]["line"] == 1 and not detail["internal"]
assert detail["statement"] == "min (2 * (1 / 4)) (3 / 25) = 3 / 25"
for change in ["source", "selection", "module", "missing", "scanner"]:
    report = deepcopy(original)
    entries = report["results"][row["index"]]["helper_details"]
    if change == "missing":
        entries.pop()
    elif change == "scanner":
        report["helper_details_sha256"] = "0" * 64
    elif change == "source":
        entries[i]["source"]["text"] += " -- altered"
    elif change == "selection":
        entries[i]["selection"][1] += 1
    else:
        entries[i]["module"] = "Balance"
    try:
        replay.checked_report(root, manifest, report)
    except ValueError:
        print("Rejected", change)
    else:
        raise AssertionError(change)
# An unsigned report can lie about pretty printing. Archive validation alone cannot detect this.
altered = deepcopy(original)
altered["results"][row["index"]]["helper_details"][i]["statement"] = "False"
replay.checked_report(root, manifest, altered)
assert altered != original
print("Altered pretty printing passes structural checks and differs from the fresh Lean report")
