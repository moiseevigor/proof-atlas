"""Recheck newly recovered chains together and describe each applied theorem."""

import json
import os
from pathlib import Path
import subprocess

from .call_types import argument_paths
from .replay import sha
from .roles import library_roots

CHECKER = Path(__file__).with_name("JointPaths.lean")


def evidence(nodes, steps, decls, calls):
    needed = sorted({step[k] for step in steps for k in ("origin", "target")})
    statements = {}
    for i, entry in zip(needed, decls, strict=True):
        if entry["name"] != nodes[i]["name"] or not entry["statement"].strip():
            raise ValueError("Unexpected theorem in joint import")
        statements[str(i)] = entry
    checked = []
    for step, call in zip(steps, calls, strict=True):
        if not call["result"].strip():
            raise ValueError("Missing Lean result type")
        rows = []
        for path, row in zip(argument_paths(step["route"]), call["arguments"], strict=True):
            if (
                not row["actual"].strip()
                or not row["expected"].strip()
                or not isinstance(row["binder"], str)
                or type(row["instance"]) is not bool
                or type(row["proposition"]) is not bool
            ):
                raise ValueError("Invalid joint argument")
            rows.append(dict(row, path=path))
        checked.append(dict(step, arguments=rows, result=call["result"]))
    return dict(checker_sha256=sha(CHECKER.read_bytes()), theorems=statements, calls=checked)


def verify(work, lean, files, nodes, steps, import_paths):
    if not steps:
        raise ValueError("No newly joined paths to check")
    # Count repeated manuscript paths once at the same formal occurrence.
    unique = {(s["origin"], s["target"], s["route"]): s for s in steps}
    needed = sorted({s[k] for s in steps for k in ("origin", "target")})
    names = {m: f for f, m in files.items()}
    for file, module in files.items():
        dest = (work / "indexed").joinpath(*module.split(".")).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.hardlink_to(work / file)
    modules = sorted({nodes[i]["module"] for i in needed})
    imports = "\n".join("import " + ".".join("«" + p + "»" for p in module.split(".")) for module in modules)
    script = work / "AtlasJointPaths.lean"
    script.write_text(CHECKER.read_text().replace("-- ATLAS_IMPORTS", imports))
    (work / "theorems.tsv").write_text(
        "".join(f'{names[nodes[i]["module"]]}\t{nodes[i]["module"]}\t{nodes[i]["name"]}\n' for i in needed)
    )
    (work / "steps.tsv").write_text(
        "".join(f'{nodes[a]["name"]}\t{nodes[b]["name"]}\t{route}\n' for a, b, route in unique)
    )
    roots = [work / "indexed", *library_roots(work, files.values(), import_paths)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)))
    subprocess.check_output([lean, script.name], cwd=work, env=env, stderr=subprocess.STDOUT, text=True)

    def read(name):
        return [json.loads(line) for line in (work / name).read_text().splitlines()]

    return evidence(nodes, unique.values(), read("checked.jsonl"), read("joint.jsonl"))
