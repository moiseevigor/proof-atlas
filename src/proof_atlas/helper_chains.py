"""Look for new middle declarations using theorem bodies from trusted objects."""

from collections import defaultdict
from contextlib import ExitStack
import gzip
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from .citations import chain_inventory
from .project import build
from .replay import compare_packet, module_bytes, packet, sha
from .tracing import check_graph, PORTS

HERE = Path(__file__).parent


def stage(work, terms, objects):
    modules = {}
    for term in terms:
        name = term["module"]
        if not all(part.isidentifier() for part in name.split(".")):
            raise ValueError("Invalid native module")
        if modules.setdefault(name, term["hash"]) != term["hash"]:
            raise ValueError("Conflicting module hashes")
    if not modules:
        raise ValueError("No indexed modules")
    files = {}
    with ExitStack() as stack:
        locations = [Path(p) if Path(p).is_dir() else stack.enter_context(ZipFile(p)) for p in objects]
        for i, (name, digest) in enumerate(modules.items()):
            raw = next(
                (data for loc in locations for data in module_bytes(loc, name) if sha(data) == digest), None
            )
            if raw is None:
                raise ValueError(f"{name}: no compiled object matching {digest}")
            file = f"module{i}.olean"
            files[file] = name
            (work / file).write_bytes(raw)
    (work / "objects.txt").write_text("".join(f + "\n" for f in files))
    return files, modules


def graph(terms, files, lines, archived):
    owners = defaultdict(list)
    refs = {}
    for line in lines:
        file, (name, targets) = json.loads(line)
        owners[name].append(files[file])
        refs[name] = set(targets)
    ambiguous = {name: sorted(ms) for name, ms in owners.items() if len(ms) != 1}
    indexes = {t["name"]: i for i, t in enumerate(terms)}
    for t, body in zip(terms, archived, strict=True):
        name = t["name"]
        if owners.get(name) != [t["module"]] or refs[name] != body:
            raise ValueError(f"{name}: theorem owner or proof references differ")
    for name in sorted(owners.keys() - indexes.keys() - ambiguous.keys()):
        indexes[name] = len(indexes)
    nodes = []
    for name in indexes:
        links = {str(indexes[k]): "" for k in refs[name] if k in indexes}
        nodes.append(dict(name=name, module=owners[name][0], links=dict(type={}, value=links)))
    return nodes, ambiguous


def occurrences(data):
    seen = set()
    todo = [(data["value"], "value")]
    routes = {}
    while todo:
        node, route = todo.pop()
        if node in seen:
            continue
        seen.add(node)
        kind = data["kind"][node]
        if kind == 4:
            routes.setdefault(data["payloads"][node]["name"], route)
        for port, child in reversed(list(zip(PORTS[kind], data["children"][node], strict=True))):
            todo.append((child, route + "/" + port))
    return routes


def export(work, lean, files, nodes, needed):
    filenames = {m: f for f, m in files.items()}
    lines = []
    for i in sorted(needed):
        item = nodes[i]
        if any(c in item["name"] for c in "\t\n\r"):
            raise ValueError("Invalid theorem name")
        lines.append(f'{filenames[item["module"]]}\t{item["name"]}\t{i}.json\n')
    (work / "extra.tsv").write_text("".join(lines))
    (work / "Export.lean").write_bytes((HERE / "Export.lean").read_bytes())
    subprocess.check_output([lean, "-o", "Export.olean", "Export.lean"], cwd=work, stderr=subprocess.STDOUT)
    subprocess.check_output(
        [lean, HERE / "HelperPackets.lean"],
        cwd=work,
        env=dict(os.environ, LEAN_PATH=str(work)),
        stderr=subprocess.STDOUT,
    )


def supplement(
    project, terms, books, report, archived, objects, lean, site, check_joins=False, import_paths=()
):
    version = subprocess.check_output([lean, "--version"], text=True, stderr=subprocess.STDOUT).strip()
    if (
        "version 4.33.1," not in version
        or json.loads((project / "atlas.config.json").read_bytes()).get("lean") != "4.33.1"
    ):
        raise ValueError("Expected Lean 4.33.1")
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        files, modules = stage(work, terms, objects)
        lines = subprocess.check_output(
            [lean, "--run", HERE / "ProofReferences.lean"], cwd=work, text=True, stderr=subprocess.STDOUT
        )
        nodes, ambiguous = graph(terms, files, lines.splitlines(), archived)
        expanded = chain_inventory(nodes, books)
        changes = []
        witnesses = []
        for old, new in zip(report["chains"]["paths"], expanded["paths"], strict=True):
            if old["common"] or not new["common"]:
                continue
            witnesses.append(
                dict(
                    book=old["book"],
                    origin=old["origin"],
                    middle=old["middle"],
                    target=old["target"],
                    repeated=old["repeated"],
                    previous=old["status"],
                    common=new["common"],
                    left=new["left"],
                    right=new["right"],
                )
            )
        steps = [step for w in witnesses for step in w["left"] + w["right"]]
        needed = {step[k] for step in steps for k in ("origin", "target")}
        if needed:
            export(work, lean, files, nodes, needed)
        routes = {}
        helpers = {}
        for i in sorted(needed):
            raw = (work / f"{i}.json").read_bytes()
            data = json.loads(raw)
            check_graph(data)
            if data["name"] != nodes[i]["name"]:
                raise ValueError("Wrong theorem packet")
            if i < len(terms):
                saved = packet(project, i, terms[i])
                saved.pop("lean", None)
                saved.pop("trace", None)
                compare_packet(saved, data, data["name"])
            else:
                helpers[str(i)] = dict(name=data["name"], module=nodes[i]["module"], sha=sha(raw))
            routes[i] = occurrences(data)
        for step in steps:
            step["route"] = routes[step["origin"]][nodes[step["target"]]["name"]]
        for old, new in zip(report["chains"]["paths"], expanded["paths"], strict=True):
            if old["status"] != new["status"]:
                changes.append(
                    {
                        k: new[k]
                        for k in (
                            "book",
                            "origin",
                            "middle",
                            "target",
                            "repeated",
                            "status",
                            "incoming",
                            "outgoing",
                            "common",
                        )
                    }
                    | dict(previous=old["status"])
                )
        result = dict(
            lean=version,
            scope="Unsigned theorem-body reference scan of digest-matched modules only. Name matches do not establish a common import environment or mathematical support.",
            modules=modules,
            excluded=ambiguous,
            theorems=len(nodes),
            indexed=len(terms),
            indexes=report["indexes"],
            counts=expanded["counts"],
            changes=changes,
            witnesses=witnesses,
            helpers=helpers,
        )
        if check_joins:
            from .joint_paths import verify

            result["joint"] = verify(work, lean, files, nodes, steps, import_paths)
            result["scope"] = (
                "Newly joined paths only. Lean checked fresh copies of the participating theorems in one import environment and compared argument types at the recorded calls. Additional imports are trusted. No source reconstruction or semantic validation."
            )
        if site:
            build(project, site)
            for name, digest in result["indexes"].items():
                if sha((site / name).read_bytes()) != digest:
                    raise ValueError("Index changed during build")
            for i in helpers:
                with (site / f"terms/helper-{i}.gz").open("xb") as f:
                    f.write(gzip.compress((work / f"{i}.json").read_bytes(), mtime=0))
            from .chain_attachment import embed

            embed(site, result)
        return result
