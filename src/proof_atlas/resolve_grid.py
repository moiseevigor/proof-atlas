"""What can be decided when some selectors or assumptions are unknown?"""

from itertools import product
import json
from pathlib import Path

from . import answers, grids, rules
from .bridges import run_comparison
from .replay import canonical, sha


def violations_for(grid, request):
    sizes = [len(axis["choices"]) for axis in grid["plan"]["axes"]]
    known = request["known"]
    violations = []
    for point, row in zip(product(*(range(n) for n in sizes)), grid["results"], strict=True):
        facts = [v == k for v, k in zip(point, known) if k is not None]
        facts.extend(row["cells"][i]["holds"] for i in request["required"])
        violations.append({j for j, holds in enumerate(facts) if not holds})
    return violations


def irreducible(violations):
    core = sorted(set().union(*violations.values()))
    for j in core.copy():
        trial = set(core) - {j}
        if all(trial & missed for missed in violations.values()):
            core.remove(j)
    witnesses = [next(i for i, v in violations.items() if set(core) & v == {j}) for j in core]
    return dict(core=core, witnesses=witnesses)


def diagnose(grid, request):
    violations = violations_for(grid, request)
    distance = min(map(len, violations))
    if not distance:
        return None
    nearest = [dict(row=i, release=sorted(v)) for i, v in enumerate(violations) if len(v) == distance]
    return dict(irreducible(dict(enumerate(violations))), nearest=nearest)


def support(grid, request, result):
    if bool(result["yes"]) == bool(result["no"]):
        return None
    return irreducible(
        {
            i: v
            for i, v in enumerate(violations_for(grid, request))
            if grid["results"][i]["cells"][-1]["holds"] != bool(result["yes"])
        }
    )


def outside(grid, request, result):
    if result["yes"] and result["no"]:
        return []
    matches = []
    for i, (probe, row) in enumerate(
        zip(grid["plan"].get("probes", []), grid.get("probes", []), strict=True)
    ):
        if (
            all(k is None or k == v for k, v in zip(request["known"], probe["values"], strict=True))
            and all(row["cells"][j]["holds"] for j in request["required"])
            and not result["yes" if row["cells"][-1]["holds"] else "no"]
        ):
            matches.append(i)
    return matches


def resolve(grid, request):
    axes = grid["plan"]["axes"]
    sizes = [len(a["choices"]) for a in axes]
    known, required = request["known"], request["required"]
    if (
        request["grid"] != grid["digest"]
        or set(request)
        - {"grid", "known", "required", "result", "diagnosis", "support", "outside", "rule", "answer"}
        or not isinstance(known, list)
        or len(known) != len(sizes)
        or any(k is not None and (type(k) is not int or not 0 <= k < size) for k, size in zip(known, sizes))
        or not isinstance(required, list)
        or any(type(i) is not int or not 0 <= i < len(grid["conditions"]) for i in required)
        or required != sorted(set(required))
    ):
        raise ValueError("Invalid grid digest, choice or hypothesis index")
    points = list(product(*(range(n) for n in sizes)))
    yes, no = [], []
    for i, (point, row) in enumerate(zip(points, grid["results"], strict=True)):
        if all(k is None or k == v for k, v in zip(known, point)) and all(
            row["cells"][j]["holds"] for j in required
        ):
            (yes if row["cells"][-1]["holds"] else no).append(i)
    minimum = []
    if yes or no:
        missing = [i for i, k in enumerate(known) if k is None and sizes[i] > 1]
        for mask in range(1 << len(missing)):
            columns = [i for j, i in enumerate(missing) if mask & (1 << j)]
            if minimum and len(columns) > len(minimum[0]):
                continue

            def projections(rows):
                return {tuple(points[r][i] for i in columns) for r in rows}

            if projections(yes).isdisjoint(projections(no)):
                if minimum and len(columns) < len(minimum[0]):
                    minimum = []
                minimum.append(columns)
    result = dict(yes=yes, no=no, minimum=minimum)
    if "result" in request and canonical(result) != canonical(request["result"]):
        raise ValueError("Saved answer does not match the grid")
    if "diagnosis" in request and canonical(request["diagnosis"]) != canonical(diagnose(grid, request)):
        raise ValueError("Saved conflict does not match the grid")
    for key, compute in (("support", support), ("outside", outside), ("rule", rules.rule)):
        if key in request and canonical(request[key]) != canonical(compute(grid, request, result)):
            raise ValueError(f"Saved {key} does not match the grid")
    return result


def proof(grid, request, result):
    sizes = [len(a["choices"]) for a in grid["plan"]["axes"]]
    known = ", ".join("none" if i is None else f"some {i}" for i in request["known"])
    template = Path(__file__).with_name("ResolveGrid.lean").read_text()
    extra = ""
    if not result["yes"] and not result["no"]:
        data = diagnose(grid, request)
        witnesses = ", ".join(f"some {i}" for i in data["witnesses"])
        nearest = ", ".join(f"({v['row']}, {v['release']})" for v in data["nearest"])
        extra = f"""
theorem atlasConflict :
    AtlasResolve.conflict {sizes} (atlasTruth% {grid["size"]}) [{known}] {request["required"]} {data["core"]} =
    (true, [{witnesses}], [{nearest}]) := by decide +kernel

run_meta do
  for a in ← collectAxioms `atlasConflict do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {{a}}"
"""
    if bool(result["yes"]) != bool(result["no"]):
        data = support(grid, request, result)
        witnesses = ", ".join(f"some {i}" for i in data["witnesses"])
        extra = f"""
theorem atlasSupport :
    AtlasResolve.support {sizes} (atlasTruth% {grid["size"]}) [{known}] {request["required"]} {data["core"]} {str(bool(result["yes"])).lower()} =
    (true, [{witnesses}]) := by decide +kernel
"""
    if grid.get("probes") and not (result["yes"] and result["no"]):
        points = []
        for probe in grid["plan"]["probes"]:
            values = ", ".join(f"some {v}" if type(v) is int else "none" for v in probe["values"])
            points.append(f"[{values}]")
        answer = "(some true)" if result["yes"] else "(some false)" if result["no"] else "none"
        extra += f"""
theorem atlasOutside :
    AtlasResolve.outside [{", ".join(points)}] (atlasProbeTruth% {len(points)}) [{known}] {request["required"]} {answer} =
    {outside(grid, request, result)} := by decide +kernel
"""
    return (
        grid["source"]
        + "\n"
        + template
        + f"""
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem atlasResolution :
    AtlasResolve.resolve {sizes} (atlasTruth% {grid["size"]}) [{known}] {request["required"]} =
    ({result["yes"]}, {result["no"]}, {result["minimum"]}) := by decide +kernel

run_meta do
  for a in ← collectAxioms `atlasResolution do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {{a}}"
"""
        + extra
    )


def check(
    root,
    request,
    compile_proof=False,
    objects=None,
    lean="lean",
    source=None,
    rule_proof=None,
    *,
    save_guide=None,
    title=None,
    explanation=None,
    replay_answer=False,
):
    from .premises import evidence
    from .reading_guides import attached_guide

    _, terms, report, _, _ = evidence(root, None)
    config = json.loads((root / "atlas.config.json").read_bytes())
    guide = attached_guide(config["replayEvidence"])
    if not guide or "grid" not in guide:
        raise ValueError("Attach a checked grid first")
    grid = guide["grid"]
    result = resolve(grid, request)
    attached = answers.find(guide, request)
    if "answer" in request and (not attached or request["answer"] != attached["digest"]):
        raise ValueError("Saved answer does not match this guide")
    if replay_answer and (not attached or rule_proof or save_guide):
        raise ValueError("Replay requires a matching answer and no new proof or guide")
    if save_guide and (attached or not title or not explanation):
        raise ValueError("Supply a new selection, title and explanation")
    if not save_guide and (title is not None or explanation is not None):
        raise ValueError("Use --save-guide to attach notes")
    axes = grid["plan"]["axes"]
    outcome = (
        "mixed"
        if result["yes"] and result["no"]
        else "true" if result["yes"] else "false" if result["no"] else "inconsistent"
    )
    response = dict(
        grid=grid["digest"],
        known=request["known"],
        required=request["required"],
        result=result,
        outcome=outcome,
        minimum_parameters=[[axes[j]["parameter"] for j in cols] for cols in result["minimum"]],
        rule=rules.rule(grid, request, result),
        compiled=False,
    )
    if outcome != "mixed":
        facts = [
            dict(parameter=a["parameter"], value=a["choices"][k]["label"])
            for k, a in zip(request["known"], axes)
            if k is not None
        ]
        facts.extend(grid["conditions"][i] for i in request["required"])
        response.update(facts=facts, outside=outside(grid, request, result))
        if outcome == "inconsistent":
            response["diagnosis"] = diagnose(grid, request)
        else:
            response["support"] = support(grid, request, result)
    if attached:
        response["archived_answer"] = {
            k: attached[k] for k in ("digest", "title", "explanation", "status", "statement", "axioms")
        }
    if not compile_proof:
        if objects or source or rule_proof or save_guide or replay_answer:
            raise ValueError("Use --compile to check a proof or write Lean source")
        return response
    custom = attached["custom"] if replay_answer else rule_proof.read_text() if rule_proof else None
    script = proof(grid, request, result) + rules.source(grid, request, response["rule"], custom)
    _, modules, _ = grids.prepare(terms, report, grid["plan"])
    record = run_comparison(root, terms, report, objects, lean, script, modules)
    if canonical(record.pop("rows")) != canonical(grid["results"] + grid.get("probes", [])):
        raise ValueError("Recompiled grid differs from archive")
    response["rule"].update(record)
    if custom is not None:
        response["rule"]["status"] = "proved"
    if replay_answer:
        if script != attached["source"] or any(record[k] != attached[k] for k in ("statement", "axioms")):
            raise ValueError("Fresh Lean answer differs from archive")
        response["replayed_answer"] = attached["digest"]
    if save_guide:
        item = answers.entry(grid, request, custom, title, explanation, record["statement"], record["axioms"])
        guide.setdefault("answers", []).append(item)
        answers.validate(guide)
        with save_guide.open("x") as handle:
            json.dump(guide, handle, ensure_ascii=False, indent=2)
        response["saved_answer"] = item["digest"]
    if source:
        with source.open("x") as handle:
            handle.write(script)
    return dict(response, compiled=True, source_sha256=sha(script.encode()), lean=report["lean"])
