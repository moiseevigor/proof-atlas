"""Revisit every reported shared proof argument in hash-matched native modules."""

from pathlib import Path
import json
import subprocess
import sys
import tempfile
from proof_atlas.replay import sha, module_bytes, canonical

root, report, library = map(Path, sys.argv[1:])
terms = json.loads((root / "atlas.json").read_bytes())
data = json.loads(report.read_bytes())
replay = json.loads(json.loads((root / "atlas.config.json").read_bytes())["replayEvidence"]["report"])
assert sha(canonical(replay)) == data["report_sha256"]
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    files = set()

    def key(i):
        t = terms[i]
        name = t["hash"] + ".olean"
        if name not in files:
            raw = next(x for x in module_bytes(library, t["module"]) if sha(x) == t["hash"])
            (work / name).write_bytes(raw)
            files.add(name)
        return name + ":" + t["name"]

    lines = []
    for group in data["groups"]:
        assert len({u["target"] for u in group["uses"]}) >= 2
        for use in group["uses"]:
            lines.append(
                "\t".join(
                    [
                        key(group["origin"]),
                        key(use["target"]),
                        group["binder"],
                        use["route"],
                        use["argument"],
                        use["domain"],
                        use["proof"] or "",
                        use["first_use"] or "",
                    ]
                )
            )
    assert lines
    (work / "shared.tsv").write_text("\n".join(lines) + "\n")
    (work / "files.txt").write_text("\n".join(sorted(files)) + "\n")
    prefix = Path(__file__).with_name("ReplayInputs.lean").read_text().split("def checkResult")[0]
    (work / "Check.lean").write_text(prefix + Path(__file__).with_name("ReplayShared.lean").read_text())
    subprocess.run(["lean", "--run", "Check.lean"], cwd=work, check=True)
