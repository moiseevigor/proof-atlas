"""Compile trusted comparisons of actual outer domains in imported Lean theorems."""

import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from .replay import canonical, sha


def names(items, field):
    result = [item[field] for item in items]
    if (
        not result
        or len(set(result)) != len(result)
        or not all(all(part.isidentifier() for part in name.split(".")) for name in result)
    ):
        raise ValueError("Expected distinct Lean names")
    return result


def case_theorem(plan):
    """Check all and only the listed natural-number assignments, including joint feasibility."""
    cases = plan["cases"]
    columns = cases["columns"]
    rows = cases["rows"]
    if (
        not isinstance(columns, list)
        or not 1 <= len(columns) <= 8
        or any(not isinstance(c, str) or not c.isidentifier() for c in columns)
        or len(set(columns)) != len(columns)
        or not isinstance(rows, list)
        or not 1 <= len(rows) <= 64
        or any(
            not isinstance(r, list)
            or len(r) != len(columns)
            or any(type(n) is not int or not 0 <= n < 2**53 for n in r)
            for r in rows
        )
        or len(set(map(tuple, rows))) != len(rows)
    ):
        raise ValueError("Expected distinct rows of natural counts and distinct column names")
    if plan["results"][-1]["name"] != "AtlasCases.exhaustive":
        raise ValueError("The final case result must be AtlasCases.exhaustive")
    predicates = []
    used = set()
    for ref in plan["inputs"]:
        args = ref["arguments"]
        if not isinstance(args, list) or not set(args) <= set(columns):
            raise ValueError("Unknown input column")
        used.update(args)
        predicates.append(" ".join([ref["alias"], *args]))
    if used != set(columns):
        raise ValueError("Every column must occur in a predicate")
    options = ["(" + " ∧ ".join(f"{c} = {n}" for c, n in zip(columns, row)) + ")" for row in rows]

    # Partition by the most balanced available column cut. At a leaf the
    # arithmetic solver has one proposed assignment, not a long disjunction.
    def split(indices, indent):
        if len(indices) == 1:
            i = indices[0]
            witness = "(by omega)"
            if i < len(rows) - 1:
                witness = f"(Or.inl {witness})"
            return indent + "exact " + "(Or.inr " * i + witness + ")" * i + "\n"
        cuts = []
        for j, c in enumerate(columns):
            values = sorted({rows[i][j] for i in indices})
            for value in values[:-1]:
                left = [i for i in indices if rows[i][j] <= value]
                right = [i for i in indices if rows[i][j] > value]
                cuts.append((abs(len(left) - len(right)), j, value, left, right))
        _, j, value, left, right = min(cuts)
        return (
            indent
            + f"by_cases h{len(indent)} : {columns[j]} ≤ {value}\n"
            + indent
            + "· "
            + split(left, indent + "  ").lstrip()
            + indent
            + "· "
            + split(right, indent + "  ").lstrip()
        )

    pattern = "rfl" if len(columns) == 1 else "⟨" + ", ".join(["rfl"] * len(columns)) + "⟩"
    return (
        "set_option maxHeartbeats 1500000 in\ntheorem AtlasCases.exhaustive ("
        + " ".join(columns)
        + " : Nat) :\n    "
        + " ∧ ".join(predicates)
        + " ↔\n    "
        + " ∨\n    ".join(options)
        + " := by\n  unfold "
        + " ".join(names(plan["inputs"], "alias"))
        + "\n  constructor\n  · intro facts\n"
        + split(list(range(len(rows))), "    ")
        + "  · rintro ("
        + " | ".join([pattern] * len(rows))
        + ") <;> decide\n"
    )


def source(plan, body, entries, terms, report):
    if report["mode"] not in ("source", "objects") or not report.get("classifier_sha256"):
        raise ValueError("A bridge needs classified replay")
    if not all(isinstance(t, str) and t.strip() for t in (body, plan["question"], plan["limit"])):
        raise ValueError("Missing proof or explanation")
    aliases = names(plan["inputs"], "alias")
    results = names(plan["results"], "name")
    if (
        len(aliases) < 2
        or any("." in a for a in aliases)
        or any(not isinstance(r["text"], str) or not r["text"].strip() for r in plan["results"])
    ):
        raise ValueError("Expected at least two inputs and explained results")
    modules, definitions, positions = {}, [], set()
    for ref in plan["inputs"]:
        name, path = ref["declaration"], ref["route"]
        if not re.fullmatch(r"type/(body/)*domain", path) or (name, path) in positions:
            raise ValueError("Expected distinct outer binder routes")
        positions.add((name, path))
        (note,) = [
            e
            for e in entries
            if e["article"] == plan["article"]
            and e["statement"] == plan["statement"]
            and e["declaration"] == name
            and e["route"] == path
        ]
        (i,) = [i for i, t in enumerate(terms) if t["name"] == name]
        term = terms[i]
        module = term["module"]
        row = report["results"][i]
        object_hash = row["archived_object" if report["mode"] == "source" else "object"]
        (domain,) = [h for h in row["inputs"] if h["route"] == path]
        if (
            domain["instance"]
            or not domain["proposition"]
            or domain["display"] != note["domain"]
            or not domain["name"].isidentifier()
            or not all(p.isidentifier() for p in (module + "." + name).split("."))
            or modules.setdefault(module, term["hash"]) != object_hash
            or term["hash"] != object_hash
        ):
            raise ValueError("Invalid bridge input")
        definitions.append(
            f"noncomputable def {ref['alias']} := atlasDomain% {module} {name} {path.count('/body')} {domain['name']}"
        )
    template = Path(__file__).with_name("Bridge.lean").read_text()
    header = template.replace("-- ATLAS_IMPORTS", "\n".join("import " + m for m in modules))

    def quoted(xs):
        return "[" + ", ".join("``" + x for x in xs) + "]"

    audit = f"""open Lean in
run_meta do
  let results ← {quoted(results)}.mapM fun n =>
    atlasResult n {quoted(aliases)}
  IO.FS.writeFile "results.json" (toJson results).compress
"""
    if "cases" in plan:
        body = case_theorem(plan) + "\n" + body
    return header + "\n" + "\n".join(definitions) + "\n\n" + body + "\n" + audit, modules


def validate_bridge(bridge, entries, terms, report):
    plan = bridge["plan"]
    script, _ = source(plan, bridge["body"], entries, terms, report)
    if script != bridge["source"] or sha(script.encode()) != bridge["sha256"]:
        raise ValueError("Bridge source mismatch")
    for result, spec in zip(bridge["results"], plan["results"], strict=True):
        if (
            result["name"] != spec["name"]
            or not isinstance(result["type"], str)
            or not result["type"].strip()
            or result["aliases"] != names(plan["inputs"], "alias")
            or not isinstance(result["axioms"], list)
            or set(result["axioms"]) - {"propext", "Classical.choice", "Quot.sound"}
        ):
            raise ValueError("Unexpected bridge theorem, aliases or axioms")
    if bridge["digest"] != sha(canonical([report["lean"], plan, bridge["sha256"], bridge["results"]])):
        raise ValueError("Bridge report mismatch")


def compile_bridge(root, plan, body, objects, lean):
    from .premises import evidence
    from .reading_guides import attached_guide

    _, terms, report, _, _ = evidence(root, None)
    guide = attached_guide(json.loads((root / "atlas.config.json").read_bytes())["replayEvidence"])
    if not guide:
        raise ValueError("Attach an input guide before comparing hypotheses")
    verify = plan is None and body is None
    if verify:
        if "bridge" not in guide:
            raise ValueError("No archived comparison to recompile")
        plan, body = guide["bridge"]["plan"], guide["bridge"]["body"]
    elif plan is None or body is None:
        raise ValueError("Supply both a comparison plan and a proof")
    if (report["mode"] == "objects") != (objects is not None):
        raise ValueError("Supply --objects only for a library replay")
    script, modules = source(plan, body, guide["entries"], terms, report)
    results = run_comparison(root, terms, report, objects, lean, script, modules)
    digest = sha(script.encode())
    bridge = dict(
        plan=plan,
        body=body,
        source=script,
        sha256=digest,
        results=results,
        digest=sha(canonical([report["lean"], plan, digest, results])),
    )
    validate_bridge(bridge, guide["entries"], terms, report)
    if verify and canonical(guide["bridge"]) != canonical(bridge):
        raise ValueError("Recompiled comparison differs from the archive")
    return dict(guide, bridge=bridge)


def run_comparison(root, terms, report, objects, lean, script, modules):
    """Run a trusted comparison in a fresh directory against the replayed modules."""
    if (report["mode"] == "objects") != (objects is not None):
        raise ValueError("Supply --objects only for a library replay")
    if subprocess.check_output([lean, "--version"], text=True).strip() != report["lean"]:
        raise ValueError("Lean version differs from the replay")
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        env = os.environ.copy()
        if objects is None:
            from .replay import replay_sources

            stage = folder / "indexed"
            fresh = replay_sources(root, terms, lean, folder, classify_inputs=True, stage=stage)
            for actual, saved in zip(fresh, report["results"], strict=True):
                if any(actual[k] != saved[k] for k in ("source", "packet", "inputs", "axioms", "spans")):
                    raise ValueError("Recompiled inputs differ from the attached replay")
            for term, row in zip(terms, fresh, strict=True):
                if sha((stage / (term["module"] + ".olean")).read_bytes()) != row["fresh_object"]:
                    raise ValueError("Staged object differs from source replay")
            env["LEAN_PATH"] = str(stage)
        else:
            stage = objects
            env["LEAN_PATH"] = os.pathsep.join([work, str(objects.resolve()), env.get("LEAN_PATH", "")])
            for module, digest in modules.items():
                path = Path(*module.split(".")).with_suffix(".olean")
                raw = (stage / path).read_bytes()
                if sha(raw) != digest:
                    raise ValueError("Object mismatch for " + module)
                (folder / path).parent.mkdir(parents=True, exist_ok=True)
                (folder / path).write_bytes(raw)
        (folder / "BridgeCheck.lean").write_text(script)
        subprocess.check_output(
            [lean, "BridgeCheck.lean"], cwd=folder, env=env, stderr=subprocess.STDOUT, text=True
        )
        results = json.loads((folder / "results.json").read_bytes())
    return results
