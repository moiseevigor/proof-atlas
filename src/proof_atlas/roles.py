"""Classify binder domains in a fresh Lean environment and check their archived paths."""

import json
import os
from pathlib import Path
import subprocess

from .context import application
from .inputs import mapped_inputs
from .tracing import source_routes

LEGACY = Path(__file__).with_name("InputRolesV1.lean")
CLASSIFIER = Path(__file__).with_name("InputRoles.lean")


def classify(work, module, name, lean, *, imports=None):
    # The caller supplies simple identifiers from the trusted self-contained module.
    if not module.isidentifier() or not name.isidentifier():
        raise ValueError("Expected simple Lean identifiers")
    code = CLASSIFIER.read_text().replace("ATLAS_THEOREM", name).replace("ATLAS_MODULE", module, 1)
    script = work / ("Inspect" + module + ".lean")
    script.write_text(code)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(work) + os.pathsep + (str(imports) if imports else env.get("LEAN_PATH", ""))
    return json.loads(
        subprocess.check_output([lean, script.name], cwd=work, env=env, stderr=subprocess.STDOUT, text=True)
    )


def domains(packet, *, legacy=False):
    """Enumerate positive forall binders under syntactic conjunctions, in order."""
    stack = [(packet["type"], "type", "", [])]
    while stack:
        node, route, branch, locals_ = stack.pop()
        kind = packet["kind"][node]
        children = packet["children"][node]
        if kind == 7:
            payload = packet["payloads"][node]
            row = dict(
                route=route + "/domain",
                name=payload["binderName"],
                branch=branch,
                instance=payload["binderInfo"] == "instImplicit",
            )
            if locals_:
                row["locals"] = locals_
            yield row
            stack.append((children[1], route + "/body", branch, locals_))
        elif kind == 8 and not legacy:
            item = dict(name=packet["payloads"][node]["declName"], route=route + "/value")
            stack.append((children[2], route + "/body", branch, [*locals_, item]))
        elif kind == 10:
            stack.append((children[0], route + "/expr", branch, locals_))
        elif kind == 5:
            head, args = application(packet, node)
            if head == "And" and len(args) == 2:
                stack.append((args[1], route + "/arg", branch + "R", locals_))
                stack.append((args[0], route + "/fn/arg", branch + "L", locals_))


def checked_roles(packet, roles, plan, claim, *, legacy=False):
    """Reconstruct all structural and editorial fields. Sort judgments require Lean."""
    links = {}
    if plan:
        statements = {s["id"]: s for s in plan["statements"]}
        positions = {key: i for i, key in enumerate(statements)}
        traces = source_routes(packet) if "trace" in packet else {}
        statement = statements[claim]
        mapping = mapped_inputs(statement, packet, traces)
        refs = {item["statement"]: item["premises"] for item in mapping.values()}
        if "measurement" in statement:
            from .measurement import condition_sources

            paths = {item["route"] for item in domains(packet, legacy=legacy)}
            for span, ref in condition_sources(statement, statements).items():
                for path in paths.intersection(traces.get(span, {})):
                    if path in refs and refs[path] != [ref]:
                        raise ValueError("Inconsistent measurement premise")
                    refs[path] = [ref]
        for path, ids in refs.items():
            links[path] = [dict(id=ref, index=positions[ref], title=statements[ref]["title"]) for ref in ids]
    result = []
    if not isinstance(roles, list):
        raise ValueError("Expected an ordered input list")
    for expected, row in zip(domains(packet, legacy=legacy), roles, strict=True):
        if (
            row["route"] != expected["route"]
            or row["name"] != expected["name"]
            or type(row["proposition"]) is not bool
            or not isinstance(row["display"], str)
            or not row["display"].strip()
        ):
            raise ValueError("Input classification differs from the archived binder")
        definitions = []
        for item, actual in zip(expected.get("locals", []), row.get("locals", []), strict=True):
            if (
                item["name"] != actual["name"]
                or item["route"] != actual["route"]
                or not isinstance(actual["display"], str)
                or not actual["display"].strip()
            ):
                raise ValueError("Local definition differs from the archived binder")
            definitions.append(dict(**item, display=actual["display"]))
        if definitions:
            expected["locals"] = definitions
        result.append(
            dict(
                **expected,
                proposition=row["proposition"],
                display=row["display"],
                premises=links.get(expected["route"], []),
            )
        )
    return result


LIBRARY = Path(__file__).with_name("LibraryInputs.lean")


def library_code(modules, *, legacy=False):
    imports = []
    for module in sorted(modules):
        parts = module.split(".")
        if not all(p.isidentifier() for p in parts):
            raise ValueError("Invalid library module name")
        imports.append("import " + ".".join("«" + p + "»" for p in parts))
    prefix, sep, _ = (LEGACY if legacy else CLASSIFIER).read_text().partition("run_meta do")
    if not sep or prefix.count("import «ATLAS_MODULE»") != 1:
        raise ValueError("Unexpected input classifier template")
    return prefix.replace("import «ATLAS_MODULE»", "\n".join(imports)) + LIBRARY.read_text()


def library_roots(work, modules, import_paths):
    roots = [Path(p).resolve(strict=True) for p in import_paths]
    if not all(p.is_dir() for p in roots):
        raise ValueError("Use Lean library directories for --import-path")
    # Lean resolves the first directory containing the package root. Fill holes
    # inside indexed namespaces without replacing any digest-matched module.
    for package in sorted({m.split(".")[0] for m in modules if "." in m}):
        for root in roots:
            for dependency in (root / package).rglob("*.olean"):
                dest = work / "indexed" / dependency.relative_to(root)
                if not dest.exists() and dependency.is_file():
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    dest.symlink_to(dependency)
    return roots


def classify_library(work, terms, lean, import_paths):
    """Import the staged object copies first, then explicit trusted library roots."""
    modules = {t["module"] for t in terms}
    if any(not all(p.isidentifier() for p in t["name"].split(".")) for t in terms):
        raise ValueError("Library input classification requires simple dotted declaration names")
    roots = library_roots(work, modules, import_paths)
    (work / "roles.tsv").write_text("".join(t["module"] + "\t" + t["name"] + "\n" for t in terms))
    script = work / "AtlasLibraryInputs.lean"
    script.write_text(library_code(modules))
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [work / "indexed", *roots]))
    subprocess.check_output([lean, script.name], cwd=work, env=env, stderr=subprocess.STDOUT, text=True)
    return [json.loads(line) for line in (work / "roles.jsonl").read_text().splitlines()]
