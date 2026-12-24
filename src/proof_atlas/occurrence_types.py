"""Opt-in kernel judgments at exact, independently resolved expression positions."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from .bindings import binding
from .citation_review import position
from .helper_chains import stage
from .local_modules import dependencies, support_sources
from .project import verify_packet
from .replay import annotations, compare_packet, sha, source_jobs
from .roles import library_roots
from .tracing import check_graph


def script(module):
    if not all(p.isidentifier() for p in module.split(".")):
        raise ValueError("Invalid module name")
    header = "import " + ".".join("«" + p + "»" for p in module.split(".")) + "\n"
    prefix, sep, _ = Path(__file__).with_name("Export.lean").read_text().partition("def main : IO")
    if not sep:
        raise ValueError("Missing native expression exporter")
    return header + prefix + Path(__file__).with_name("OccurrenceTypes.lean").read_text()


def run(work, env, *args):
    return subprocess.check_output(args, cwd=work, env=env, stderr=subprocess.STDOUT, text=True)


def source_inputs(root, terms):
    jobs, _ = source_jobs(root, terms)
    sources = {term["module"]: src.decode() for _, term, src, _ in jobs}
    support = support_sources(annotations(root) or {}, root / "lean")
    return {**sources, **support}, dependencies(sources, support)


def compile_selected(root, terms, module, indexed, lean, env):
    sources, graph = source_inputs(root, terms)
    indexed.mkdir()
    built = {}
    for name in graph:
        if name not in graph[module]:
            continue
        source = sources[name]
        path = indexed / (name + ".lean")
        path.write_text(source)
        obj = path.with_suffix(".olean")
        output = run(indexed, env, lean, "-o", obj.name, path.name)
        if output.strip():
            raise ValueError("Unexpected compilation diagnostics: " + output)
        built[name] = dict(source=sha(path.read_bytes()), object=sha(obj.read_bytes()))
    return built


def checked(packet, routes, rows):
    for path, row in zip(routes, rows, strict=True):
        node, scope = position(packet, path)
        if row["route"] != path or row["scope"] != [p for p, _ in scope]:
            raise ValueError("Kernel traversal differs from the archived scope")
        if packet["kind"][node] == 0:
            owner = binding(packet, path)["binder"]
            if row.get("binder") != owner:
                raise ValueError("Kernel local differs from the archived binder")
        elif "binder" in row:
            raise ValueError("Unexpected local at this occurrence")
        if ("expected" in row) != path.endswith("/arg"):
            raise ValueError("Missing or unexpected argument check")
        for field in ("expression", "type", "expected") if "expected" in row else ("expression", "type"):
            if not isinstance(row[field], str) or not row[field].strip():
                raise ValueError("Missing kernel display")
        row["node"] = node
    return rows


def infer(project, index, routes, *, compile_sources=False, objects=(), import_paths=(), lean="lean"):
    """Match the imported theorem graph before releasing any occurrence judgment."""
    if bool(compile_sources) == bool(objects) or (import_paths and not objects):
        raise ValueError("Choose trusted source compilation or native objects with optional imports")
    root = Path(project)
    terms = json.loads((root / "atlas.json").read_bytes())
    if type(index) is not int or not 0 <= index < len(terms):
        raise ValueError("Unknown theorem index")
    term = terms[index]
    module = term["module"]
    name = term["name"]
    if not all(p.isidentifier() for p in name.split(".")):
        raise ValueError("Invalid declaration name")
    code = script(module)
    saved = verify_packet(root / f"terms/{index}.gz", term, terms)
    check_graph(saved)
    if (
        not routes
        or any(not isinstance(p, str) or not position(saved, p) for p in routes)
        or len(set(routes)) != len(routes)
    ):
        raise ValueError("Select distinct valid occurrence paths")
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        indexed = work / "indexed"
        env = dict(os.environ, LEAN_PATH=str(indexed))
        version = run(work, env, lean, "--version").strip()
        if "version 4.33.1," not in version:
            raise ValueError("Occurrence checks require Lean 4.33.1")
        if compile_sources:
            modules = compile_selected(root, terms, module, indexed, lean, env)
        else:
            stage(work, [term], objects)
            target = indexed.joinpath(*module.split(".")).with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            target.hardlink_to(work / "module0.olean")
            roots = library_roots(work, [module], import_paths)
            env["LEAN_PATH"] = os.pathsep.join(map(str, [indexed, *roots]))
            modules = {module: dict(object=sha(target.read_bytes()))}
        (work / "positions.txt").write_text("\n".join([module, name, *routes]) + "\n")
        (work / "Inspect.lean").write_text(code)
        run(work, env, lean, "Inspect.lean")
        imported = json.loads((work / "imported.json").read_bytes())
        compare_packet({k: v for k, v in saved.items() if k not in ("lean", "trace")}, imported, name)
        rows = checked(saved, routes, json.loads((work / "types.json").read_bytes()))
    return dict(
        name=name,
        packet=term["sha"],
        mode="source" if compile_sources else "objects",
        lean=version,
        checker=sha(code.encode()),
        module=module,
        modules=modules,
        object_identical=modules[module]["object"] == term["hash"],
        positions=rows,
    )


def render(project, index, report):
    from .replay import packet
    from .study import standalone

    saved = packet(Path(project), index, {"sha": report["packet"]})
    return standalone("judgment", dict(mode="geometry", packet=saved, report=report))
