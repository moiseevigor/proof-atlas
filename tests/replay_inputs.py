"""Replay generic alignments on trusted archived Lean 4.33.1 modules."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from proof_atlas.inputs import inspect_inputs


def replay(project, modules, indices):
    terms = json.loads((project / "atlas.json").read_bytes())
    lines = []
    for i in indices:
        term = terms[i]
        module = modules / (term["module"] + ".olean")
        if not module.exists():
            module = modules.joinpath(*term["module"].split(".")).with_suffix(".olean")
        if hashlib.sha256(module.read_bytes()).hexdigest() != term["hash"]:
            raise ValueError(f"{module}: compiled edition mismatch")
        report = inspect_inputs(project, i)
        rows = report["inputs"]
        result = report["result"]
        links = [row["binder"] + "," + (row["first_use"] or "") for row in rows if row["binder"]]
        if len(links) != len(rows):
            if not result:
                # The native replay must confirm a definition mismatch and each residual domain.
                links.append("let-stop," + ",".join(row["statement"] for row in rows[len(links):]))
                lines.append("\t".join([str(module), term["name"], *links]))
                continue
            fields = [
                "result",
                result["statement"],
                result["proof"],
                result["head"],
                result["name"],
                str(result["arity"]),
                str(len(rows) - len(links)),
            ]
            fields.extend(result.get(key, "") for key in ["target", "equality", "transported"])
            links.append(",".join(fields))
        lines.append("\t".join([str(module), term["name"], *links]))
    if not lines or "version 4.33.1," not in subprocess.check_output(["lean", "--version"], text=True):
        raise ValueError("Supply theorem indices and Lean 4.33.1")
    with tempfile.TemporaryDirectory() as tmp:
        manifest = Path(tmp) / "routes.tsv"
        manifest.write_text("\n".join(lines))
        subprocess.run(["lean", "--run", Path(__file__).with_name("ReplayInputs.lean"), manifest], check=True)


if __name__ == "__main__":
    replay(Path(sys.argv[1]), Path(sys.argv[2]), map(int, sys.argv[3:]))
