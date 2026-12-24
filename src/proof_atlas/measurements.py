"""Where can a noisy integer measurement distinguish two worked models?"""

import json
from pathlib import Path

from .bridges import run_comparison
from .replay import canonical, sha


def predictions(guide, plan):
    ids = plan["answers"]
    if (
        not isinstance(ids, list)
        or len(ids) != 2
        or any(type(i) is not int or not 0 <= i < len(guide["answers"]) for i in ids)
    ):
        raise ValueError("Select two attached answers")
    a, b = [guide["answers"][i]["selection"] for i in ids]
    changes = [i for i, (v, w) in enumerate(zip(a["known"], b["known"], strict=True)) if v != w]
    if a["required"] != b["required"] or len(changes) != 1:
        raise ValueError("Hold all assumptions and all but one selector fixed")
    pos = changes[0]
    axis = guide["grid"]["plan"]["axes"][pos]
    if any(r["known"][pos] is None for r in (a, b)):
        raise ValueError("Both models must be fixed")
    return pos, [axis["choices"][r["known"][pos]]["lean"] for r in (a, b)]


def source(guide, plan, module):
    pos, (a, b) = predictions(guide, plan)
    grid = guide["grid"]
    domains = {v["route"].count("/body") for v in grid["conditions"]}
    binder = [i for i in range(len(domains) + len(grid["plan"]["axes"])) if i not in domains][pos]
    target = grid["plan"]["target"]
    if not isinstance(plan["unit"], str) or not plan["unit"].strip():
        raise ValueError("Name the measurement unit")
    observed, diffs = plan["observed"], plan["differences"]
    seen = set()
    for rows, width in [(observed, 2), (diffs, 3)]:
        if not isinstance(rows, list) or not 1 <= len(rows) <= 16:
            raise ValueError("Expected 1 to 16 labels per group")
        for r in rows:
            if (
                not isinstance(r, list)
                or len(r) != width
                or any(type(v) is not int or abs(v) > 10**9 for v in r)
                or r[0] < 0
                or r[0] in seen
                or (width == 3 and r[1] == r[2])
            ):
                raise ValueError("Invalid or duplicate measurement")
            seen.add(r[0])
    fixed = " ∧ ".join(f"(modelA {i} = ({x}) ∧ modelB {i} = ({x}))" for i, x in observed)
    difference = " ∧ ".join(f"(modelA {i} = ({x}) ∧ modelB {i} = ({y}))" for i, x, y in diffs)
    labels = " ∨ ".join(f"i = {i}" for i, _, _ in diffs)
    intervals = " ∨ ".join(f"(i = {i} ∧ 2 * e < {abs(x-y)})" for i, x, y in diffs)
    cases = "\n".join(
        f"  by_cases h{i} : i = {i}\n  · subst i; simp [modelA, modelB] <;> omega" for i, _, _ in diffs
    )
    script = f"""import Lean
import {module}
open Lean Meta

run_meta do
  let .thmInfo info ← getConstInfo `{target} | throwError "expected imported theorem"
  forallBoundedTelescope info.type (some {binder}) fun _ rest => do
    unless rest.isForall && (← isDefEq rest.bindingDomain! (← mkArrow (mkConst ``Nat) (mkConst ``Int))) do
      throwError "the varied parameter must have type Nat → Int"

def modelA : Nat → Int := {a}
def modelB : Nat → Int := {b}

theorem readings : {fixed} := by decide
theorem predictions : {difference} := by decide

theorem different (i : Nat) : modelA i ≠ modelB i ↔ {labels} := by
  simp [modelA, modelB] <;> (repeat' split) <;> simp_all <;> omega

def fits (x e z : Int) : Prop := x - e ≤ z ∧ z ≤ x + e

theorem common (x y e : Int) (_he : 0 ≤ e) :
    (∃ z, fits x e z ∧ fits y e z) ↔ x - y ≤ 2*e ∧ y - x ≤ 2*e := by
  unfold fits
  constructor
  · rintro ⟨z, hx, hy⟩
    omega
  · intro h
    by_cases hxy : x ≤ y
    · exact ⟨y - e, by omega⟩
    · exact ⟨x - e, by omega⟩

theorem separates (i : Nat) (e : Int) (he : 0 ≤ e) :
    (¬ ∃ z, fits (modelA i) e z ∧ fits (modelB i) e z) ↔ {intervals} := by
  rw [common _ _ _ he]
{cases}
  have eq : modelA i = modelB i := by
    apply Classical.byContradiction
    intro hn
    have := (different i).mp hn
    omega
  rw [eq]
  omega
"""
    names = ["readings", "predictions", "different", "common", "separates"]
    if "early_ceiling" in plan:
        cap = plan["early_ceiling"]
        if type(cap) is not int or abs(cap) > 10**9 or any(x <= cap for _, x in observed):
            raise ValueError("Early ceiling must be below all observed readings")
        facts = " ∧ ".join(f"later {i} = ({x})" for i, x in observed)
        among = " ∨ ".join(f"i = {i}" for i, _ in observed)
        split = " | ".join(["rfl"] * len(observed))
        script += f"""
theorem observedOnly (later before : Nat → Int) (i : Nat)
    (readings : {facts}) (label : {among}) (early : before i ≤ ({cap})) :
    before i < later i := by
  rcases label with {split} <;> omega
"""
        names.append("observedOnly")
    if type(plan.get("shared_offset", False)) is not bool:
        raise ValueError("Expected a boolean shared_offset flag")
    if plan.get("shared_offset"):
        gaps = [(0, observed[0][0])] + [(x - y, i) for i, x, y in diffs]
        low, left = min(gaps)
        high, right = max(gaps)
        script += Path(__file__).with_name("SharedOffset.lean").read_text()
        script += f"""
theorem gapBounds (i : Nat) :
    ({low}) ≤ modelA i - modelB i ∧ modelA i - modelB i ≤ ({high}) := by
{cases}
  have eq : modelA i = modelB i := by
    apply Classical.byContradiction
    intro hn
    have := (different i).mp hn
    omega
  rw [eq]
  omega

theorem allDesigns (c e : Int) (hc : 0 ≤ c) (he : 0 ≤ e) :
    (∀ labels, SharedOffset.possible labels modelA modelB c e) ↔
      {max(-low,high)} ≤ 2*c + 2*e ∧ {high-low} ≤ 4*e := by
  constructor
  · intro h
    have hp := (SharedOffset.overlap [{left},{right}] modelA modelB c e hc he).mp (h _)
    have hl := hp.1 {left} (by simp)
    have hr := hp.1 {right} (by simp)
    have hd := hp.2 {right} (by simp) {left} (by simp)
    simp [modelA, modelB] at hl hr hd
    omega
  · intro h labels
    apply (SharedOffset.overlap labels modelA modelB c e hc he).mpr
    constructor
    · intro i _
      have := gapBounds i
      omega
    · intro i _ j _
      have := gapBounds i
      have := gapBounds j
      omega
"""
        names.extend(["SharedOffset.overlap", "SharedOffset.pairTest", "gapBounds", "allDesigns"])
    script += (
        """
private def checkedClaim (name : Name) : MetaM Json := do
  let .thmInfo info ← getConstInfo name | throwError "expected theorem"
  if (← getEnv).getModuleIdxFor? name |>.isSome then throwError "expected local certificate"
  let axioms ← collectAxioms name
  for a in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"
  return Json.mkObj [("name",toJson name.toString),("type",toJson (← ppExpr info.type).pretty),
    ("axioms",toJson (axioms.map Name.toString))]

run_meta do
  let claims ← ["""
        + ", ".join("`" + n for n in names)
        + """].mapM checkedClaim
  IO.FS.writeFile "results.json" (toJson claims).compress
"""
    )
    return script, names


def entry(guide, plan, claims, module):
    script, names = source(guide, plan, module)
    if (
        not isinstance(claims, list)
        or [c["name"] for c in claims] != names
        or any(
            not c["type"].strip()
            or not isinstance(c["axioms"], list)
            or set(c["axioms"]) - {"propext", "Quot.sound", "Classical.choice"}
            for c in claims
        )
    ):
        raise ValueError("Invalid measurement claims")
    data = dict(
        plan=plan,
        answers=[guide["answers"][i]["digest"] for i in plan["answers"]],
        source=script,
        sha256=sha(script.encode()),
        claims=claims,
    )
    return dict(data, digest=sha(canonical(data)))


def validate(guide, terms):
    stored = guide["measurement"]
    if canonical(
        entry(guide, stored["plan"], stored["claims"], terms[guide["grid"]["index"]]["module"])
    ) != canonical(stored):
        raise ValueError("Measurement record mismatch")


def compile_measurement(root, plan, objects, lean):
    from .premises import evidence
    from .reading_guides import attached_guide

    _, terms, report, _, _ = evidence(root, None)
    guide = attached_guide(json.loads((root / "atlas.config.json").read_bytes())["replayEvidence"])
    if not guide or not guide.get("answers"):
        raise ValueError("Attach two answers first")
    verify = plan is None
    if verify:
        if "measurement" not in guide:
            raise ValueError("Supply a measurement plan")
        plan = guide["measurement"]["plan"]
    term = terms[guide["grid"]["index"]]
    script, _ = source(guide, plan, term["module"])
    result = run_comparison(root, terms, report, objects, lean, script, {term["module"]: term["hash"]})
    record = entry(guide, plan, result, term["module"])
    if verify and canonical(record) != canonical(guide["measurement"]):
        raise ValueError("Fresh measurement differs from archive")
    if record != guide.get("measurement"):
        guide.pop("recorded", None)
    return dict(guide, measurement=record)
