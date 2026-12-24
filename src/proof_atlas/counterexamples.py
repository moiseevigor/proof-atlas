"""Check concrete failures of one hypothesis against the actual imported theorem type."""

import json
from pathlib import Path

from .bridges import run_comparison
from .replay import canonical, sha

TEMPLATE = Path(__file__).with_name("Counterexample.lean")


def prepare(terms, report, cases):
    if not isinstance(cases, list) or not cases:
        raise ValueError("Supply at least one counterexample")
    indexed = {t["name"]: i for i, t in enumerate(terms)}
    modules, records, proofs = {}, [], []
    seen = set()
    for j, case in enumerate(cases):
        target, drop, values = case["target"], case["drop"], case["values"]
        if target not in indexed or (target, drop) in seen or not case["explanation"].strip():
            raise ValueError("Expected distinct explained hypothesis tests")
        seen.add((target, drop))
        i = indexed[target]
        module = terms[i]["module"]
        if not all(p.isidentifier() for field in (target, module, drop) for p in field.split(".")):
            raise ValueError("Expected simple dotted Lean names")
        if modules.setdefault(module, terms[i]["hash"]) != terms[i]["hash"]:
            raise ValueError("Conflicting module hashes")
        inputs = report["results"][i]["inputs"]
        params = []
        selected = None
        for pos, row in enumerate(inputs):
            if row["route"] != "type/" + pos * "body/" + "domain" or row["instance"]:
                raise ValueError("Use direct outer binders without typeclass instances")
            if not row["proposition"]:
                params.append(row["name"])
            elif row["name"] == drop:
                if selected is not None:
                    raise ValueError("Ambiguous hypothesis name")
                selected = pos
        if selected is None or len(set(params)) != len(params) or set(values) != set(params):
            raise ValueError("Select one hypothesis and supply every data parameter exactly once")
        if not all(isinstance(v, str) and v.strip() for v in values.values()):
            raise ValueError("Expected Lean expressions for parameter values")
        args = ", ".join("(" + values[k] + ")" for k in params)
        name = f"AtlasFailure{j}"
        proofs.append(
            f"theorem {name} : atlasFailure% {module} {target} {selected} {drop} [{args}] := by\n  first | decide | simp [List.subset_def]"
        )
        records.append(
            dict(name=name, index=i, route=inputs[selected]["route"], domain=inputs[selected]["display"])
        )
    if len({report["results"][r["index"]].get("environment") for r in records}) != 1:
        raise ValueError("Use a single replay environment")
    header = "\n".join("import " + m for m in modules)
    script = TEMPLATE.read_text().replace("-- ATLAS_IMPORTS", header) + "\n" + "\n\n".join(proofs)
    names = ", ".join("`" + r["name"] for r in records)
    script += f'\n\nrun_meta do\n  let results ← [{names}].mapM failureResult\n  IO.FS.writeFile "results.json" (Lean.toJson results).compress\n'
    return script, modules, records


def certificate(report, cases, script, records, results):
    rows = []
    for record, result in zip(records, results, strict=True):
        if (
            result["name"] != record["name"]
            or not result["type"].strip()
            or not isinstance(result["axioms"], list)
            or set(result["axioms"]) - {"propext", "Quot.sound", "Classical.choice"}
        ):
            raise ValueError("Unexpected counterexample certificate")
        rows.append(dict(record, type=result["type"], axioms=result["axioms"]))
    data = dict(cases=cases, source=script, sha256=sha(script.encode()), results=rows)
    return dict(data, digest=sha(canonical([report["lean"], data])))


def validate(terms, report, data):
    script, _, records = prepare(terms, report, data["cases"])
    expected = certificate(report, data["cases"], script, records, data["results"])
    if canonical(data) != canonical(expected):
        raise ValueError("Counterexample record mismatch")


def compile_cases(root, cases, objects, lean):
    from .premises import evidence
    from .reading_guides import attached_guide

    _, terms, report, digest, _ = evidence(root, None)
    config = json.loads((root / "atlas.config.json").read_bytes())
    guide = attached_guide(config["replayEvidence"]) or dict(report=digest, entries=[])
    verify = cases is None
    if verify:
        if "counterexamples" not in guide:
            raise ValueError("Supply a case list or an archived counterexample")
        cases = guide["counterexamples"]["cases"]
    script, modules, records = prepare(terms, report, cases)
    results = run_comparison(root, terms, report, objects, lean, script, modules)
    data = certificate(report, cases, script, records, results)
    if verify and canonical(data) != canonical(guide["counterexamples"]):
        raise ValueError("Recompiled counterexamples differ from archive")
    return dict(guide, counterexamples=data)
