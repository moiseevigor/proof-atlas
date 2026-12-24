"""Check whether substituting one proof reference reduces the reported axiom set."""

import json
from pathlib import Path

from . import axiom_routes
from .bridges import run_comparison
from .replay import canonical, packet, sha

TEMPLATE = Path(__file__).with_name("Alternative.lean")


def prepare(root, terms, report, plan, body):
    if not report.get("axiom_checker_sha256"):
        raise ValueError("Attach a replay with --check-axioms first")
    old, replacement, arity = plan["original"], plan["replacement"], plan["arity"]
    if type(arity) is not int or arity < 0 or not plan["targets"] or not body.strip():
        raise ValueError("Expected a proof, ordered targets and nonnegative application arity")
    indexed = {t["name"]: i for i, t in enumerate(terms)}
    modules, records, commands = {}, [], []
    visited = set()
    for j, item in enumerate(plan["targets"]):
        target = item["name"]
        if target in visited or target not in indexed or not item["explanation"].strip():
            raise ValueError("Expected distinct explained targets from the index")
        visited.add(target)
        i = indexed[target]
        term, row = terms[i], report["results"][i]
        module = term["module"]
        if not all(
            p.isidentifier() for field in (old, replacement, target, module) for p in field.split(".")
        ):
            raise ValueError("Expected simple dotted Lean names")
        if modules.setdefault(module, term["hash"]) != term["hash"]:
            raise ValueError("Conflicting module hashes")
        refs = axiom_routes.routes(packet(root, i, term), "value")
        groups = row["axiom_routes"]["groups"]
        if old not in refs or not any(old in group["names"] for group in groups):
            raise ValueError("Expected a direct proof reference carrying axiom dependencies")
        before = sorted({a for group in groups for a in group["axioms"]})
        records.append(dict(target=target, before=before, original=old, route=refs[old], index=i))
        fresh = f"AtlasSubstitution{j}"
        commands.append(
            f"  let r{j} ← AtlasAlternative.substitute `{module} `{target} `{old} `{replacement} `{fresh} {arity}"
        )
        old, replacement, arity = target, fresh, 0
    if len({report["results"][r["index"]].get("environment") for r in records}) != 1:
        raise ValueError("Use one replay environment")
    header = "\n".join("import " + m for m in modules)
    source = TEMPLATE.read_text().replace("-- ATLAS_IMPORTS", header).replace("-- ATLAS_PROOF", body)
    results = ", ".join(f"r{i}" for i in range(len(records)))
    source += (
        "\nrun_meta do\n"
        + "\n".join(commands)
        + f'\n  IO.FS.writeFile "results.json" (toJson [{results}]).compress\n'
    )
    return source, modules, records


def comparison(report, plan, body, script, records, results):
    rows = []
    for record, result in zip(records, results, strict=True):
        after = sorted(result["after"])
        if (
            result["target"] != record["target"]
            or sorted(result["before"]) != record["before"]
            or not set(after) < set(record["before"])
            or set(after) - {"Classical.choice", "Quot.sound", "propext"}
            or len(set(after)) != len(after)
            or not result["statement"].strip()
        ):
            raise ValueError("Expected the same theorem with a strict reduction in reported axioms")
        rows.append(dict(record, after=after, statement=result["statement"]))
    data = dict(plan=plan, body=body, source=script, sha256=sha(script.encode()), results=rows)
    return dict(data, digest=sha(canonical([report["lean"], data])))


def validate(root, terms, report, data):
    script, _, records = prepare(root, terms, report, data["plan"], data["body"])
    expected = comparison(report, data["plan"], data["body"], script, records, data["results"])
    if canonical(data) != canonical(expected):
        raise ValueError("Alternative proof record mismatch")


def compile_alternative(root, plan, body, objects, lean):
    from .premises import evidence
    from .reading_guides import attached_guide

    _, terms, report, digest, _ = evidence(root, None)
    config = json.loads((root / "atlas.config.json").read_bytes())
    guide = attached_guide(config["replayEvidence"]) or dict(report=digest, entries=[])
    verify = plan is None and body is None
    if verify and "alternative" in guide:
        saved = guide["alternative"]
        plan, body = saved["plan"], saved["body"]
    if plan is None or body is None:
        raise ValueError("Supply a substitution plan and proof or an archived alternative")
    script, modules, records = prepare(root, terms, report, plan, body)
    results = run_comparison(root, terms, report, objects, lean, script, modules)
    data = comparison(report, plan, body, script, records, results)
    if verify and canonical(data) != canonical(saved):
        raise ValueError("Recompiled alternative differs from archive")
    return dict(guide, alternative=data)
