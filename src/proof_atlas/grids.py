"""A finite product of closed inputs checked against one imported theorem."""

from itertools import product
from math import prod
from pathlib import Path
import json

from .bridges import run_comparison
from .replay import canonical, sha

TEMPLATE = Path(__file__).with_name("Grid.lean")


def prepare(terms, report, plan):
    target = plan["target"]
    i = next((i for i, t in enumerate(terms) if t["name"] == target), None)
    if i is None:
        raise ValueError("Unknown grid theorem")
    term = terms[i]
    module = term["module"]
    if not all(p.isidentifier() for field in (target, module) for p in field.split(".")):
        raise ValueError("Expected simple dotted Lean names")
    params, conditions = [], []
    for pos, row in enumerate(report["results"][i]["inputs"]):
        if row["route"] != "type/" + pos * "body/" + "domain" or row["instance"]:
            raise ValueError("Use direct outer binders without instances")
        if row["proposition"]:
            conditions.append(dict(name=row["name"], domain=row["display"], route=row["route"]))
        else:
            params.append(row["name"])
    axes = plan["axes"]
    if (
        not params
        or not conditions
        or len(set(params)) != len(params)
        or [a["parameter"] for a in axes] != params
    ):
        raise ValueError("Use each parameter once in binder order and at least one hypothesis")
    if len(plan["questions"]) != len(conditions) + 1 or not all(
        isinstance(s, str) and s.strip() for s in plan["questions"]
    ):
        raise ValueError("Supply one question per hypothesis and one for the conclusion")
    for axis in axes:
        choices = axis["choices"]
        if not axis["label"].strip() or not isinstance(choices, list) or not choices:
            raise ValueError("Each grid axis needs a label and choices")
        for field in ("label", "lean"):
            names = [item[field] for item in choices]
            if not all(isinstance(v, str) and v.strip() for v in names) or len(set(names)) != len(names):
                raise ValueError("Supply distinct labels and expressions on each axis")
    size = prod(len(a["choices"]) for a in axes)
    if not 2 <= size <= 256:
        raise ValueError("Expected 2 to 256 grid points")
    script = TEMPLATE.read_text().replace("-- ATLAS_IMPORTS", "import " + module)
    names = []
    points = list(product(*(a["choices"] for a in axes)))
    probes = plan.get("probes", [])
    if not isinstance(probes, list) or len(probes) > 32:
        raise ValueError("Supply at most 32 outside cases")
    seen = set()
    for case in probes:
        if not case["explanation"].strip() or not isinstance(case["values"], list):
            raise ValueError("Explain each outside case")
        point = []
        outside = False
        for axis, item in zip(axes, case["values"], strict=True):
            if type(item) is int and 0 <= item < len(axis["choices"]):
                point.append(axis["choices"][item])
            elif isinstance(item, dict) and all(
                isinstance(item[k], str)
                and item[k].strip()
                and all(item[k].strip() != v[k].strip() for v in axis["choices"])
                for k in ("lean", "label")
            ):
                point.append(item)
                outside = True
            else:
                raise ValueError("Expected a choice index or a new labelled expression")
        key = tuple(v["lean"].strip() for v in point)
        if not outside or key in seen:
            raise ValueError("Expected distinct cases extending the menu")
        seen.add(key)
        points.append(point)
    for j, point in enumerate(points):
        args = ", ".join("(" + v["lean"] + ")" for v in point)
        name = f"AtlasPoint{j}" if j < size else f"AtlasProbe{j-size}"
        names.append("`" + name)
        script += f"\ntheorem {name} : atlasGrid% {module} {target} [{args}] := by decide\n"
    script += "\nrun_meta do\n  let results ← [" + ", ".join(names) + "].mapM AtlasGrid.readRow\n"
    script += '  IO.FS.writeFile "results.json" (Lean.toJson results).compress\n'
    meta = dict(
        index=i,
        conditions=conditions,
        size=size,
        conclusion="type" + "/body" * (len(params) + len(conditions)),
    )
    return script, {module: term["hash"]}, meta


def certificate(report, plan, script, meta, results):
    if not isinstance(results, list) or len(results) != meta["size"] + len(plan.get("probes", [])):
        raise ValueError("Missing grid points")
    for j, row in enumerate(results):
        cells = row["cells"]
        if (
            row["name"] != (f"AtlasPoint{j}" if j < meta["size"] else f"AtlasProbe{j-meta['size']}")
            or len(cells) != len(meta["conditions"]) + 1
            or not isinstance(row["axioms"], list)
            or set(row["axioms"]) - {"propext", "Quot.sound", "Classical.choice"}
            or any(type(c["holds"]) is not bool or not c["proposition"].strip() for c in cells)
        ):
            raise ValueError("Invalid grid certificate")
        if all(c["holds"] for c in cells[:-1]) and not cells[-1]["holds"]:
            raise ValueError("Grid contradicts imported theorem")
    data = dict(
        plan=plan, source=script, sha256=sha(script.encode()), results=results[: meta["size"]], **meta
    )
    if plan.get("probes"):
        data["probes"] = results[meta["size"] :]
    return dict(data, digest=sha(canonical([report["lean"], data])))


def validate(terms, report, data):
    script, _, meta = prepare(terms, report, data["plan"])
    expected = certificate(report, data["plan"], script, meta, data["results"] + data.get("probes", []))
    if canonical(data) != canonical(expected):
        raise ValueError("Grid record mismatch")


def compile_grid(root, plan, objects, lean):
    from .premises import evidence
    from .reading_guides import attached_guide

    _, terms, report, digest, _ = evidence(root, None)
    config = json.loads((root / "atlas.config.json").read_bytes())
    guide = attached_guide(config["replayEvidence"]) or dict(report=digest, entries=[])
    verify = plan is None
    if verify:
        if "grid" not in guide:
            raise ValueError("Supply a grid plan or an archived grid")
        plan = guide["grid"]["plan"]
    script, modules, meta = prepare(terms, report, plan)
    results = run_comparison(root, terms, report, objects, lean, script, modules)
    data = certificate(report, plan, script, meta, results)
    if verify and canonical(data) != canonical(guide["grid"]):
        raise ValueError("Recompiled grid differs from archive")
    if data != guide.get("grid"):
        guide.pop("answers", None)
        guide.pop("measurement", None)
        guide.pop("recorded", None)
    return dict(guide, grid=data)
