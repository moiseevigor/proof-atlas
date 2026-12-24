"""Opt-in compilation of trusted, self-contained Lean theorem files."""

import hashlib
import json
import os
import shutil
from pathlib import Path
import re
import subprocess
import tempfile

from .tracing import PORTS, instrument, source_routes


def occurrence(packet, dependency):
    """Select the first matching constant in proof-body port order."""
    stack = [(packet["value"], "value")]
    seen = set()
    while stack:
        node, route = stack.pop()
        if node in seen:
            continue
        seen.add(node)
        kind = packet["kind"][node]
        if kind == 4 and packet["payloads"][node]["name"] == dependency:
            return route
        children = zip(PORTS[kind], packet["children"][node], strict=True)
        for port, child in reversed(list(children)):
            stack.append((child, route + "/" + port))
    raise ValueError(f"No occurrence of {dependency} in the proof body")


def compile_theorem(file, name, dependency, *, lean="lean", spans=(), classify_inputs=False):
    """Compile one selected theorem from a trusted source file."""
    return compile_module(file, {name: (dependency, spans)}, lean=lean, classify_inputs=classify_inputs)[name]


def axiom_commands(names):
    return "\n" + "".join(f"#print axioms {name}\n" for name in names)


def module_index(terms, module):
    return {t["name"]: i for i, t in enumerate(terms) if t["module"] == module}


def module_links(packet, index):
    """First occurrence per root in port order. Compare names visible through the local import closure."""
    result = {"type": {}, "value": {}}
    if len(index) < 2:
        return result
    for root, links in result.items():
        seen = set()
        todo = [(packet[root], "")]
        while todo:
            node, path = todo.pop()
            if node in seen:
                continue
            seen.add(node)
            kind = packet["kind"][node]
            if kind == 4:
                name = packet["payloads"][node]["name"]
                if name in index:
                    links.setdefault(str(index[name]), path)
            for port, child in reversed(list(zip(PORTS[kind], packet["children"][node], strict=True))):
                todo.append((child, path + "/" + port))
    return result


def compile_module(file, requests, *, lean="lean", classify_inputs=False, imports=None, save_object=False):
    """Export all requested theorems from one ordinary compilation, then trace each separately."""
    file = Path(file)
    if (
        not requests
        or not file.stem.isidentifier()
        or file.suffix != ".lean"
        or not all(n.isidentifier() for n in requests)
    ):
        raise ValueError("Use simple module and theorem names")
    source = file.read_text()
    lines = {}
    for name in requests:
        declaration = re.search(rf"^theorem {re.escape(name)}\b", source, re.M)
        if not declaration:
            raise ValueError(f"Expected a top-level theorem {name}")
        lines[name] = source.count("\n", 0, declaration.start()) + 1
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)

        env = dict(os.environ, LEAN_PATH=str(imports)) if imports else None

        def run(*args):
            return subprocess.check_output(
                [lean, *args], cwd=work, text=True, stderr=subprocess.STDOUT, env=env
            )

        if "version 4.33.1," not in run("--version"):
            raise ValueError("The included exporter targets Lean 4.33.1")
        compiled = source + axiom_commands(requests)
        (work / file.name).write_text(compiled)
        obj = file.with_suffix(".olean").name
        reports = run("-o", obj, file.name).strip().splitlines()
        if len(reports) != len(requests):
            raise ValueError("Unexpected Lean diagnostics: " + "\n".join(reports))
        object_sha = hashlib.sha256((work / obj).read_bytes()).hexdigest()
        (work / "paths.tsv").write_text("".join(f"{obj}\t{name}\t0\t0\n" for name in requests))
        run("--run", Path(__file__).with_name("Export.lean"))
        if save_object:
            shutil.copyfile(work / obj, imports / obj)
        records = {}
        for i, (name, report) in enumerate(zip(requests, reports, strict=True)):
            dependency, spans = requests[name]
            match = re.fullmatch(rf"'{re.escape(name)}' depends on axioms: \[(.*?)\]", report)
            if match:
                axioms = match[1].split(", ")
            elif report == f"'{name}' does not depend on any axioms":
                axioms = []
            else:
                raise ValueError(f"Unexpected Lean output: {report}")
            if "sorryAx" in axioms:
                raise ValueError("The theorem depends on sorryAx")
            packet = json.loads((work / f"{i}.json").read_text())
            if packet["name"] != name:
                raise ValueError("Unexpected exported theorem")
            packet["lean"] = source.strip()
            if spans:
                marked = work / file.name
                marked.write_text(instrument(packet["lean"], spans))
                variant = compile_module(marked, {name: (dependency, ())}, lean=lean, imports=imports)[name]
                if variant["axioms"] != axioms:
                    raise ValueError("Source markers changed the axiom report")
                packet["trace"] = {"spans": list(spans), "packet": variant["packet"]}
                source_routes(packet)
            result = dict(
                version="4.33.1",
                packet=packet,
                module=file.stem,
                source=compiled,
                line=lines[name],
                axioms=axioms,
                olean_sha=object_sha,
                dep=dependency,
                path=occurrence(packet, dependency),
            )
            if classify_inputs:
                from .roles import classify

                result["roles"] = classify(work, file.stem, name, lean, imports=imports)
            records[name] = result
        return records


def compile_generated(statement, source, lean):
    spec = statement["formal"]
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / (spec["module"] + ".lean")
        path.write_text(source)
        return compile_theorem(
            path,
            spec["name"],
            spec["dependency"],
            lean=lean,
            spans=[a["lean"] for a in statement["alignment"]],
        )
