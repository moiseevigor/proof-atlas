"""Check archived citation routes against trusted native Lean objects."""

from contextlib import ExitStack
from pathlib import Path
import json
import subprocess
import sys
import tempfile
from zipfile import ZipFile
from proof_atlas.replay import module_bytes, sha


def run(root, report, objects):
    terms = json.loads((root / "atlas.json").read_bytes())
    for name, pin in report["indexes"].items():
        assert sha((root / name).read_bytes()) == pin
    with tempfile.TemporaryDirectory() as tmp, ExitStack() as stack:
        work = Path(tmp)
        sources = [p if p.is_dir() else stack.enter_context(ZipFile(p)) for p in objects]

        def module(i):
            t = terms[i]
            name = t["hash"] + ".olean"
            if not (work / name).exists():
                raw = next(
                    data
                    for src in sources
                    for data in module_bytes(src, t["module"])
                    if sha(data) == t["hash"]
                )
                (work / name).write_bytes(raw)
            return [name, t["name"]]

        lines = []
        for call in report["calls"]:
            fields = (
                module(call["origin"])
                + module(call["target"])
                + [call["route"], str(int(call["remaining"])), "|".join(call["trailing"])]
            )
            fields.append(
                "#".join(
                    b + "=" + ";".join(",".join([r["binder"], r["first"], r["count"]]) for r in refs)
                    for b, refs in call["definitions"].items()
                )
            )
            for row in call["rows"]:
                refs = ";".join(
                    ",".join([r["binder"], r["first"], r["count"]]) for r in row.get("references", [])
                )
                fields.append(
                    "|".join([row["name"], row["domain"], row["argument"], row["binder"] or "", refs])
                )
            lines.append("\t".join(fields))
        assert lines
        (work / "calls.tsv").write_text("\n".join(lines) + "\n")
        prefix = Path(__file__).with_name("ReplayInputs.lean").read_text().split("def checkResult")[0]
        (work / "Calls.lean").write_text(prefix + Path(__file__).with_name("ReplayCalls.lean").read_text())
        subprocess.run(["lean", "--run", "Calls.lean"], cwd=work, check=True)


if __name__ == "__main__":
    run(Path(sys.argv[1]), json.loads(Path(sys.argv[2]).read_bytes()), list(map(Path, sys.argv[3:])))
