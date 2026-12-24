"""Locate direct references with transitive Lean axiom dependencies."""

from collections import deque
import json
import os
from pathlib import Path
import subprocess

from .tracing import PORTS

CHECKER = Path(__file__).with_name("AxiomRoutes.lean")


def ledger(root, terms):
    from .replay import sha

    data = json.loads((root / "axioms.json").read_bytes())
    if data["index"] != sha((root / "atlas.json").read_bytes()) or set(data["axioms"]) != {
        t["name"] for t in terms
    }:
        raise ValueError("Axiom ledger does not match the declaration index")
    return data["axioms"]


def routes(packet, root):
    todo = deque([(packet[root], root)])
    seen = set()
    found = {}
    while todo:
        node, route = todo.popleft()
        if node in seen:
            continue
        seen.add(node)
        kind = packet["kind"][node]
        if kind == 4:
            found.setdefault(packet["payloads"][node]["name"], route)
        for port, child in zip(PORTS[kind], packet["children"][node], strict=True):
            todo.append((child, route + "/" + port))
    return found


def compact(rows):
    from .replay import sha

    groups = {}
    paths = []
    for row in rows:
        names = groups.setdefault(tuple(row["axioms"]), [])
        if row["name"] not in names:
            names.append(row["name"])
        paths.append([row["name"], row["route"], row["axioms"]])
    digest = sha(json.dumps(paths, ensure_ascii=False, separators=(",", ":")).encode())
    return dict(groups=[dict(axioms=list(k), names=v) for k, v in groups.items()], paths_sha256=digest)


def checked(packet, expected, dependencies):
    found = set()
    rows = []
    for root in ("type", "value"):
        for name, route in routes(packet, root).items():
            deps = dependencies.get(name, [])
            if deps:
                found.update(deps)
                rows.append(dict(name=name, route=route, axioms=sorted(set(deps))))
    if sorted(found) != sorted(expected):
        raise ValueError("Reference dependencies disagree with archived axioms")
    return compact(rows)


def collect(root, work, terms, results, lean, import_paths, isolate_modules):
    from .replay import packet

    saved = ledger(root, terms)
    roots = [work / "indexed", *(Path(p).resolve(strict=True) for p in import_paths)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)))
    for isolated in (False, True):
        group = [i for i, t in enumerate(terms) if (t["module"] in isolate_modules) == isolated]
        if not group:
            continue
        modules = sorted({terms[i]["module"] for i in group})
        header = "\n".join("import " + ".".join("«" + p + "»" for p in m.split(".")) for m in modules)
        script = work / "AtlasAxiomRoutes.lean"
        script.write_text(CHECKER.read_text().replace("-- ATLAS_IMPORTS", header))
        (work / "axiom-routes.tsv").write_text(
            "".join(terms[i]["module"] + "\t" + terms[i]["name"] + "\n" for i in group)
        )
        subprocess.check_output([lean, script.name], cwd=work, env=env, stderr=subprocess.STDOUT, text=True)
        with (work / "axiom-routes.jsonl").open() as stream:
            for i, line in zip(group, stream, strict=True):
                name, (axioms, refs) = json.loads(line)
                if name != terms[i]["name"] or sorted(axioms) != sorted(saved[name]):
                    raise ValueError(f"{name}: imported axioms differ from ledger")
                graph = packet(root, i, terms[i])
                deps = {}
                for side, items in zip(("type", "value"), refs, strict=True):
                    if sorted(c for c, _ in items) != sorted(routes(graph, side)):
                        raise ValueError(f"{name}: Lean and packet constants differ in {side}")
                    for c, values in items:
                        if deps.setdefault(c, values) != values:
                            raise ValueError("Inconsistent dependencies")
                results[i]["axiom_routes"] = checked(graph, saved[name], deps)
