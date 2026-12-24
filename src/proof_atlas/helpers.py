"""Find unindexed theorem and axiom names in the modules available for replay."""

from pathlib import Path
import json
import subprocess

from .tracing import PORTS

SCANNER = Path(__file__).with_name("Helpers.lean")


def scan(work, files, lean, catalog):
    (work / "helpers.txt").write_text("".join(file + "\n" for file in files.values()))
    lines = subprocess.check_output(
        [lean, "--run", SCANNER], cwd=work, text=True, stderr=subprocess.STDOUT
    ).splitlines()
    for module, line in zip(files, lines, strict=True):
        for name, kind in json.loads(line):
            catalog.setdefault(name, []).append((module, kind))


def matches(packet, catalog, indexed):
    """First occurrence per root and name. Report all candidate owners, including collisions."""
    rows = []
    for root in ("type", "value"):
        seen = set()
        found = set()
        todo = [(packet[root], root)]
        while todo:
            node, route = todo.pop()
            if node in seen:
                continue
            seen.add(node)
            kind = packet["kind"][node]
            if kind == 4:
                name = packet["payloads"][node]["name"]
                if name in catalog and name not in indexed and name not in found:
                    found.add(name)
                    owners = [dict(module=m, kind=k) for m, k in sorted(catalog[name])]
                    rows.append(dict(name=name, route=route, candidates=owners))
            for port, child in reversed(list(zip(PORTS[kind], packet["children"][node], strict=True))):
                todo.append((child, route + "/" + port))
    return rows


def checked(packet, rows, modules, indexed):
    catalog = {}
    for row in rows:
        owners = [(entry["module"], entry["kind"]) for entry in row["candidates"]]
        if not owners or any(m not in modules or k not in ("theorem", "axiom") for m, k in owners):
            raise ValueError("Invalid helper module or declaration kind")
        if len(set(owners)) != len(owners):
            raise ValueError("Duplicate helper candidate")
        catalog[row["name"]] = owners
    return matches(packet, catalog, indexed)


DETAILS = Path(__file__).with_name("HelperDetails.lean")


def describe(work, terms, wanted, lean, import_paths):
    import os

    modules = sorted({t["module"] for t in terms})
    imports = ["import " + ".".join("«" + p + "»" for p in module.split(".")) for module in modules]
    script = work / "AtlasHelperDetails.lean"
    script.write_text(DETAILS.read_text().replace("import «ATLAS_MODULE»", "\n".join(imports)))
    (work / "callers.tsv").write_text("".join(t["module"] + "\t" + t["name"] + "\n" for t in terms))
    (work / "wanted.txt").write_text("".join(name + "\n" for name in sorted(wanted)))
    paths = [work / "indexed", *(Path(p).resolve(strict=True) for p in import_paths)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    subprocess.check_output([lean, script.name], cwd=work, env=env, stderr=subprocess.STDOUT, text=True)
    records = {}
    for line in (work / "details.jsonl").read_text().splitlines():
        item = json.loads(line)
        name = item.pop("name")
        if name in records:
            raise ValueError(f"Ambiguous helper rendering for {name}")
        records[name] = item
    if records.keys() != wanted:
        raise ValueError(f"Different helper names in Lean environment: {sorted(records.keys() ^ wanted)[:3]}")
    return records


def location(root, name, item, candidates):
    """Match Lean's selection to the local spelling. Object replay does not verify source bodies."""
    module = item["module"]
    coords = item["selection"]
    if not isinstance(item["statement"], str) or not item["statement"] or type(item["internal"]) is not bool:
        raise ValueError("Invalid reported helper statement")
    if coords is not None and (
        not isinstance(coords, list)
        or len(coords) != 4
        or any(type(n) is not int or n < 0 for n in coords)
        or not coords[0]
        or coords[:2] >= coords[2:]
    ):
        raise ValueError("Invalid helper coordinates")
    if not all(p.isidentifier() for p in module.split(".")):
        raise ValueError("Invalid helper owner")
    if module not in {c["module"] for c in candidates}:
        return None
    if coords is None or coords[0] != coords[2]:
        return None
    path = root / "lean" / (module.split(".")[-1] + ".lean")
    if not path.is_file():
        return None
    lines = path.read_text().split("\n")
    line, start, _, end = coords
    if line > len(lines) or end > len(lines[line - 1]):
        return None
    token = lines[line - 1][start:end]
    if not token or not (name == token or name.endswith("." + token)):
        return None
    return dict(file=path.name, line=line, text=lines[line - 1])


def details(root, hit, item):
    result = dict(
        module=item["module"],
        internal=item["internal"],
        statement=item["statement"],
        selection=item["selection"],
        source=location(root, hit["name"], item, hit["candidates"]),
    )

    if item["module"] not in {c["module"] for c in hit["candidates"]}:
        result["outside_scan"] = True
    return result


def explain(root, work, terms, results, lean, import_paths, isolate_modules):
    for isolated in (False, True):
        group = [i for i, t in enumerate(terms) if (t["module"] in isolate_modules) == isolated]
        if not group:
            continue
        hits = [h for i in group for h in results[i]["helpers"]]
        records = describe(work, [terms[i] for i in group], {h["name"] for h in hits}, lean, import_paths)
        for i in group:
            results[i]["helper_details"] = [
                details(root, h, records[h["name"]]) for h in results[i]["helpers"]
            ]
