"""Test deletion of one vacuous hypothesis at a time in the native kernel."""

import json
import os
from pathlib import Path
import subprocess

from .inputs import free_counts

CHECKER = Path(__file__).with_name("Omit.lean")


def candidates(packet, roles):
    """Stop when the two outer binder chains cease to coincide."""
    hypotheses = {r["route"] for r in roles if r["proposition"] and not r["instance"]}
    if not hypotheses:
        return []
    counts = free_counts(packet)
    t, v = packet["type"], packet["value"]
    rows = []
    position = 0
    while packet["kind"][t] == 7 and packet["kind"][v] == 6:
        left, t = packet["children"][t]
        right, v = packet["children"][v]
        if left != right:
            break
        suffix = "/body" * position
        route = "type" + suffix + "/domain"
        if route in hypotheses and 0 not in counts[t] and 0 not in counts[v]:
            rows.append(dict(position=position, route=route, binder="value" + suffix))
        position += 1
    return rows


def checked(expected, rows):
    result = []
    for item, row in zip(expected, rows, strict=True):
        if not all(isinstance(row.get(k), str) and row[k].strip() for k in ("original", "without")):
            raise ValueError("Missing Lean statement for omission")
        result.append(dict(**item, original=row["original"], without=row["without"]))
    return result


def collect(root, work, terms, results, lean, import_paths):
    from .replay import packet

    groups = {}
    for i, (term, result) in enumerate(zip(terms, results, strict=True)):
        result["omissions"] = []
        for item in candidates(packet(root, i, term), result["inputs"]):
            groups.setdefault(term["module"], []).append((result, item))
    roots = [work / "indexed", *(Path(p).resolve(strict=True) for p in import_paths)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)))
    # Import one owner at a time, so separate libraries can reuse declaration names.
    for module, group in groups.items():
        records = []
        for result, item in group:
            name = result["name"]
            if not all(p.isidentifier() for field in (module, name) for p in field.split(".")):
                raise ValueError("Expected simple dotted names for omission checks")
            records.append(f"{module}\t{name}\t{item['position']}")
        script = work / "AtlasOmit.lean"
        header = "import " + ".".join("«" + p + "»" for p in module.split("."))
        script.write_text(CHECKER.read_text().replace("-- ATLAS_IMPORTS", header))
        (work / "omissions.tsv").write_text("\n".join(records) + "\n")
        subprocess.check_output([lean, script.name], cwd=work, env=env, stderr=subprocess.STDOUT, text=True)
        lines = (work / "omissions.jsonl").read_text().splitlines()
        for (result, item), line in zip(group, lines, strict=True):
            result["omissions"].extend(checked([item], [json.loads(line)]))
