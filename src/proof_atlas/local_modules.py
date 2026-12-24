"""Small, source-pinned Lean projects with flat, explicit imports."""

from graphlib import TopologicalSorter, CycleError
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile


def header(source):
    """Match the reader's insertion point after the last simple import."""
    offset = 0
    end = 0
    imports = []
    for line in source.splitlines(keepends=True):
        offset += len(line)
        text = line.partition("--")[0].strip()
        if not text:
            continue
        match = re.fullmatch(r"import[ \t]+([A-Za-z_][A-Za-z_0-9]*)", text)
        if not match:
            break
        imports.append(match[1])
        end = offset
    return end, imports


def support_sources(plan, folder):
    sources = {}
    pins = plan.get("lean_support", {})
    if not isinstance(pins, dict):
        raise ValueError("Expected Lean support module digests")
    for name, pin in pins.items():
        if not name.isidentifier():
            raise ValueError("Expected a simple support module name")
        raw = (folder / (name + ".lean")).read_bytes()
        if b"\r" in raw or hashlib.sha256(raw).hexdigest() != pin:
            raise ValueError(f"Changed Lean support module {name}")
        sources[name] = raw.decode()
    return sources


def dependencies(sources, support):
    if sources.keys() & support.keys():
        raise ValueError("A support module cannot also be indexed")
    all_sources = {**support, **sources}
    names = {n.casefold() for n in all_sources}
    if len(names) != len(all_sources) or names.intersection({"lean", "init", "std"}):
        raise ValueError("Duplicate or reserved Lean module name")
    graph = {}
    for name, src in all_sources.items():
        end, imports = header(src)
        if re.search(r"^[ \t]*(?:(?:public|private|meta)\s+)*import\b", src[end:], re.M):
            raise ValueError(f"{name}: use one simple import per line before declarations")
        graph[name] = set(imports) - {"Init", "Std", "Lean"}
        missing = graph[name] - all_sources.keys()
        if missing:
            raise ValueError(f"{name}: missing local Lean module {sorted(missing)[0]}")
    if support.keys() - set().union(*graph.values()):
        raise ValueError("Unused Lean support module")
    closure = {}
    try:
        for name in TopologicalSorter(graph).static_order():
            closure[name] = {name}.union(*(closure[target] for target in graph[name]))
    except CycleError as error:
        raise ValueError("Cyclic local Lean imports") from error
    return closure


def visible(terms, scope):
    return {t["name"]: i for i, t in enumerate(terms) if t["module"] in scope}


def module_report(root, terms):
    import json
    from .lean import module_index

    plan = json.loads((root / "annotations.json").read_bytes())
    support = support_sources(plan, root / "lean")
    sources = {m: (root / "lean" / (m + ".lean")).read_text() for m in {term["module"] for term in terms}}
    scopes = dependencies(sources, support)
    all_sources = {**support, **sources}
    return {
        name: dict(
            imports=header(all_sources[name])[1],
            indexed=list(module_index(terms, name)),
            support=name in support,
            visible_modules=sorted(scopes[name] - {name}),
        )
        for name in sorted(scopes)
    }


def compile_project(sources, requests, support, lean, classify_inputs=False, catalog=None, stage=None):
    from .lean import compile_module

    order = dependencies(sources, support)
    results = {}
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for name in order:
            if not name.isidentifier():
                raise ValueError("Use simple Lean module names")
            path = folder / (name + ".lean")
            if name in support:
                path.write_text(support[name])
                report = subprocess.check_output(
                    [lean, "-o", name + ".olean", path.name],
                    cwd=folder,
                    env=dict(os.environ, LEAN_PATH=str(folder)),
                    stderr=subprocess.STDOUT,
                    text=True,
                )
                if report.strip():
                    raise ValueError(f"{name}: unexpected Lean diagnostics: {report}")
            else:
                path.write_text(sources[name])
                results[name] = compile_module(
                    path,
                    requests[name],
                    lean=lean,
                    classify_inputs=classify_inputs,
                    imports=folder,
                    save_object=True,
                )
        if stage is not None:
            import shutil

            stage.mkdir()
            for name in order:
                shutil.copyfile(folder / (name + ".olean"), stage / (name + ".olean"))
        if catalog is not None:
            from .helpers import scan

            scan(folder, {name: name + ".olean" for name in order}, lean, catalog)
    return results
