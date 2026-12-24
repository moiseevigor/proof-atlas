"""Ask Lean for domain and argument types at the article's cited calls."""

from pathlib import Path
import json
import os
import subprocess

from .citations import compare

CHECKER = Path(__file__).with_name("CallTypes.lean")


def selected(root, terms):
    if len({t["name"] for t in terms}) != len(terms):
        raise ValueError("Ambiguous declaration names in call replay")
    result = [[] for _ in terms]
    for book in json.loads((root / "books.json").read_bytes()):
        items = book["claims"] + book["passages"]
        for item in items:
            for dest in item.get("cites", {}):
                edge = compare(terms, item["ids"], items[int(dest)]["ids"])
                for step in edge["proof"]:
                    calls = result[step["origin"]]
                    if step not in calls:
                        calls.append(step)
    return result


def argument_paths(head):
    parts = head.split("/")
    while parts[-1] == "fn":
        parts.pop()
        yield "/".join(parts) + "/arg"


def checked(steps, calls):
    result = []
    for step, call in zip(steps, calls, strict=True):
        pairs = []
        for path, row in zip(argument_paths(step["route"]), call["arguments"], strict=True):
            for key in ("expected", "actual"):
                if not isinstance(row[key], str) or not row[key].strip():
                    raise ValueError("Missing Lean call type")
            pairs.append(dict(path=path, expected=row["expected"], actual=row["actual"]))
        result.append(dict(**step, arguments=pairs))
    return result


def collect(root, work, terms, results, lean, import_paths, isolate_modules):
    groups = selected(root, terms)
    if not any(groups):
        raise ValueError("No cited proof references to check")
    for result in results:
        result["call_types"] = []
    roots = [work / "indexed", *(Path(p).resolve(strict=True) for p in import_paths)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)))
    for isolated in (False, True):
        steps = [
            step
            for i, group in enumerate(groups)
            if (terms[i]["module"] in isolate_modules) == isolated
            for step in group
        ]
        if not steps:
            continue
        modules = set()
        records = []
        for step in steps:
            fields = []
            for key in ("origin", "target"):
                t = terms[step[key]]
                if not all(p.isidentifier() for field in ("module", "name") for p in t[field].split(".")):
                    raise ValueError("Expected simple dotted names for call replay")
                modules.add(t["module"])
                fields.extend((t["module"], t["name"]))
            records.append("\t".join(fields + [step["route"]]))
        imports = "\n".join(
            "import " + ".".join("«" + p + "»" for p in m.split(".")) for m in sorted(modules)
        )
        script = work / "AtlasCallTypes.lean"
        script.write_text(CHECKER.read_text().replace("-- ATLAS_IMPORTS", imports))
        (work / "calls.tsv").write_text("\n".join(records) + "\n")
        subprocess.check_output([lean, script.name], cwd=work, env=env, stderr=subprocess.STDOUT, text=True)
        lines = (work / "calls.jsonl").read_text().splitlines()
        for step, line in zip(steps, lines, strict=True):
            item = checked([step], [dict(arguments=json.loads(line))])[0]
            results[step["origin"]]["call_types"].append(item)
