"""Compare a proof's remaining type after its matched outer arguments."""

import json
import os
from pathlib import Path
import subprocess

from .inputs import inputs

CHECKER = Path(__file__).with_name("Returned.lean")


def boundary(packet):
    statement, proof = "type", "value"
    domains = []
    for row in inputs(packet):
        if row["binder"] is None:
            domains.append(row["statement"])
        else:
            statement = row["statement"].removesuffix("/domain") + "/body"
            proof = row["binder"] + "/body"
    if domains:
        return dict(statement=statement, proof=proof, domains=domains)


def checked(expected, record):
    if expected is None:
        if record is not None:
            raise ValueError("Unexpected returned type")
        return None
    if not isinstance(record, dict):
        raise ValueError("Missing returned type")
    result = expected.copy()
    for field in ("required", "inferred", "conclusion"):
        text = record.get(field)
        if not isinstance(text, str) or not text.strip():
            raise ValueError("Missing returned type display")
        result[field] = text
    return result


def collect(root, work, terms, results, lean, import_paths, isolate_modules):
    from .replay import packet

    groups = {False: [], True: []}
    for i, (term, result) in enumerate(zip(terms, results, strict=True)):
        result["returned"] = None
        item = boundary(packet(root, i, term))
        if item:
            groups[term["module"] in isolate_modules].append((term, result, item))
    roots = [work / "indexed", *(Path(p).resolve(strict=True) for p in import_paths)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)))
    for group in groups.values():
        if not group:
            continue
        records = []
        modules = set()
        for term, _, item in group:
            m, a = term["module"], term["name"]
            if not all(p.isidentifier() for field in (m, a) for p in field.split(".")):
                raise ValueError("Expected simple dotted names for returned types")
            modules.add(m)
            records.append("\t".join([m, a, item["proof"], str(len(item["domains"]))]))
        header = "\n".join("import " + ".".join("«" + p + "»" for p in m.split(".")) for m in sorted(modules))
        script = work / "AtlasReturned.lean"
        script.write_text(CHECKER.read_text().replace("-- ATLAS_IMPORTS", header))
        (work / "returned.tsv").write_text("\n".join(records) + "\n")
        subprocess.check_output([lean, script.name], cwd=work, env=env, stderr=subprocess.STDOUT, text=True)
        lines = (work / "returned.jsonl").read_text().splitlines()
        for (_, result, item), line in zip(group, lines, strict=True):
            result["returned"] = checked(item, json.loads(line))
