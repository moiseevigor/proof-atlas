"""Count binder occurrences in a verified edition, separating placement and formal role."""

from collections import Counter
import json
from pathlib import Path
import sys

from proof_atlas.inputs import input_report
from proof_atlas.project import validate
from proof_atlas.replay import checked_report, packet


def audit(project, file):
    terms = json.loads((project / "atlas.json").read_bytes())
    report = checked_report(project, validate(project, packets=True), json.loads(file.read_bytes()))
    counts = Counter()
    exceptions = []
    for term, result in zip(terms, report["results"], strict=True):
        saved = packet(project, result["index"], term)
        leading = {row["statement"]: row for row in input_report(saved)["inputs"]}
        rows = result["inputs"]
        counts["declarations"] += 1
        counts["with_branch_inputs"] += any(r["branch"] for r in rows)
        for row in rows:
            counts["inputs"] += 1
            role = "instance" if row["instance"] else "hypothesis" if row["proposition"] else "parameter"
            if row["branch"]:
                counts["conjunct_" + role] += 1
                continue
            section = "after_local_" if row.get("locals") else "leading_"
            formal = leading.pop(row["route"])
            if formal["name"] != row["name"]:
                raise ValueError(f"{term['name']}: binder mismatch")
            if formal["binder"] and [d["statement"] for d in formal.get("definitions", [])] != [
                d["route"] for d in row.get("locals", [])
            ]:
                raise ValueError(f"{term['name']}: local definitions differ")
            counts[section + role] += 1
            if role == "hypothesis":
                status = (
                    "unpaired"
                    if formal["binder"] is None
                    else "referenced" if formal["references"] else "unused"
                )
                counts[section + "hypotheses_" + status] += 1
                if status != "referenced":
                    exceptions.append(
                        dict(
                            index=result["index"],
                            name=term["name"],
                            status=status,
                            route=row["route"],
                            display=row["display"],
                            binder=formal["binder"],
                        )
                    )
        if leading:
            raise ValueError(f"{term['name']}: unclassified leading inputs")
    return dict(counts=counts, exceptions=exceptions)


if __name__ == "__main__":
    print(json.dumps(audit(Path(sys.argv[1]), Path(sys.argv[2])), indent=2, sort_keys=True))
