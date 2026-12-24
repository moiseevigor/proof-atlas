"""Reproduce the exact shared-offset design shown in the reader."""

import json
from .bridges import run_comparison
from .replay import canonical, sha


def solve(rows, c, e):
    gaps = [(i, a - b) for i, a, b in rows]
    for i, d in gaps:
        if abs(d) > 2 * (c + e):
            return dict(separate=[i])
    # Match the reader's last label on ties.
    left, low = min(reversed(gaps), key=lambda p: p[1])
    right, high = max(reversed(gaps), key=lambda p: p[1])
    if high - low > 4 * e:
        return dict(separate=[left, right])
    k = max(high - 2 * e, min(0, low + 2 * e))
    u = -(k // 2) if k >= 0 else (-k) // 2
    v = k + u
    return dict(u=u, v=v, readings=[[i, max(a + u, b + v) - e] for i, a, b in rows])


def resolve(record, request):
    p = record["plan"]
    if not p.get("shared_offset"):
        raise ValueError("A shared-offset comparison is required")
    rows = [[i, x, x] for i, x in p["observed"]] + p["differences"]
    labels = request["labels"]
    c, e = request["offset"], request["error"]
    if (
        set(request) - {"measurement", "labels", "offset", "error", "result"}
        or request["measurement"] != record["digest"]
        or not isinstance(labels, list)
        or not labels
        or any(type(i) is not int for i in labels)
        or any(type(x) is not int or not 0 <= x <= 10**9 for x in (c, e))
    ):
        raise ValueError("Invalid design or measurement digest")
    selected = [r for r in rows if r[0] in labels]
    if [r[0] for r in selected] != labels:
        raise ValueError("Supply unique labels in table order")
    result = solve(selected, c, e)
    if "separate" not in result:
        result["add"] = None
        for row in rows:
            if row[0] not in labels and "separate" in solve(selected + [row], c, e):
                result["add"] = [row[0]]
                break
        if result["add"] is None:
            result["add"] = solve(rows, c, e).get("separate")
    if "result" in request and canonical(request["result"]) != canonical(result):
        raise ValueError("Saved design result differs from the calculation")
    return result


def proof(record, request, result):
    labels = request["labels"]
    c, e = request["offset"], request["error"]
    args = f"modelA modelB {c} {e}"
    overlap = f"{args} (by decide) (by decide)"
    names = []
    script = record["source"] + "\nopen SharedOffset\nset_option maxHeartbeats 4000000\n"
    if "separate" not in result:
        u, v = result["u"], result["v"]
        cases = "".join(f"if i = {i} then ({z}) else " for i, z in result["readings"])
        script += f"""
def recorded (i : Nat) : Int := {cases}0

theorem sharedReadings :
    -({c} : Int) ≤ ({u}) ∧ ({u} : Int) ≤ {c} ∧ -({c} : Int) ≤ ({v}) ∧ ({v} : Int) ≤ {c} ∧
    ∀ i ∈ ({labels} : List Nat), fits (modelA i + ({u})) {e} (recorded i) ∧
                                fits (modelB i + ({v})) {e} (recorded i) := by
  unfold fits
  decide +kernel

theorem selected : possible {labels} {args} := by
  obtain ⟨hl,hu,vl,vu,h⟩ := sharedReadings
  exact ⟨{u},{v},hl,hu,vl,vu,recorded,h⟩
"""
        names.extend(["sharedReadings", "selected"])
        extra = result["add"]
        if extra is None:
            script += f"""
theorem noExtension : ∀ labels, possible labels {args} :=
  (allDesigns {c} {e} (by decide) (by decide)).mpr (by decide)
"""
            names.append("noExtension")
        else:
            if len(extra) == 2:
                script += f"""
theorem oneInsufficient (i : Nat) : possible (i :: {labels}) {args} := by
  obtain ⟨s,p⟩ := (overlap {labels} {overlap}).mp selected
  apply (overlap _ {overlap}).mpr
  have hi := gapBounds i
  have cross : ∀ j ∈ ({labels} : List Nat),
      (modelA i - modelB i) - (modelA j - modelB j) ≤ 4*{e} ∧
      (modelA j - modelB j) - (modelA i - modelB i) ≤ 4*{e} := by
    intro j hj
    simp at hj
    rcases hj with {" | ".join(["rfl"]*len(labels))} <;> simp only [modelA, modelB] at * <;> simp <;> omega
  constructor
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · omega
    · exact s j hj
  · intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | xt
    · rcases List.mem_cons.mp hy with rfl | yt
      · omega
      · exact (cross y yt).1
    · rcases List.mem_cons.mp hy with rfl | yt
      · exact (cross x xt).2
      · exact p x xt y yt
"""
                names.append("oneInsufficient")
            script += f"""
theorem extended : ¬ possible {labels+extra} {args} := by
  rw [overlap _ {overlap}]
  decide +kernel
"""
            names.append("extended")
    else:
        subset = result["separate"]
        script += f"""
theorem separating : ¬ possible {subset} {args} := by
  rw [overlap _ {overlap}]
  decide +kernel

theorem selected : ¬ possible {labels} {args} := by
  rintro ⟨u,v,hl,hu,vl,vu,z,h⟩
  have sub : ∀ i ∈ ({subset} : List Nat), i ∈ ({labels} : List Nat) := by decide
  exact separating ⟨u,v,hl,hu,vl,vu,z,fun i hi => h i (sub i hi)⟩

theorem emptyPossible : possible [] {args} := by
  rw [overlap _ {overlap}]
  simp
"""
        names.extend(["separating", "selected", "emptyPossible"])
        if len(subset) == 2:
            script += f"""
theorem noSingle : ∀ i ∈ ({labels} : List Nat), possible [i] {args} := by
  intro i hi
  rw [overlap _ {overlap}]
  simp at hi
  rcases hi with {" | ".join(["rfl"]*len(labels))} <;> decide +kernel
"""
            names.append("noSingle")
    return script, names


def report_source(script, names):
    script += "\nrun_meta do\n  let extra ← [" + ", ".join("`" + n for n in names) + "].mapM checkedClaim\n"
    script += """
  let .ok archived := Json.parse (← IO.FS.readFile "results.json") | throwError "missing comparison"
  IO.FS.writeFile "results.json" (Json.mkObj [("original", archived), ("design", toJson extra)]).compress
"""
    return script


def check(root, request, compile_proof=False, objects=None, lean="lean", source=None, *, recorded=False):
    from .premises import evidence
    from .reading_guides import attached_guide

    _, terms, report, _, _ = evidence(root, None)
    guide = attached_guide(json.loads((root / "atlas.config.json").read_bytes())["replayEvidence"])
    if not guide or "measurement" not in guide:
        raise ValueError("Missing measurement comparison")
    record = guide["measurement"]
    from . import recorded_run

    result = recorded_run.resolve(record, request) if recorded else resolve(record, request)
    output = dict(request, result=result, unit=record["plan"]["unit"], compiled=False)
    if not compile_proof:
        if source or objects:
            raise ValueError("Use --compile to write source or use objects")
        return output
    generate = recorded_run.proof if recorded else proof
    script, names = generate(record, request, result)
    script = report_source(script, names)
    t = terms[guide["grid"]["index"]]
    data = run_comparison(root, terms, report, objects, lean, script, {t["module"]: t["hash"]})
    if (
        canonical(data["original"]) != canonical(record["claims"])
        or [r["name"] for r in data["design"]] != names
    ):
        raise ValueError("Fresh measurement differs from archive or incomplete design")
    if source:
        with source.open("x") as handle:
            handle.write(script)
    return dict(
        output, compiled=True, claims=data["design"], source_sha256=sha(script.encode()), lean=report["lean"]
    )
