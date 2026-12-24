"""Fit entered readings to each candidate under one bounded offset per model."""


def fit(residuals, c, e):
    lo, hi = min(residuals), max(residuals)
    left, right = max(-c, hi - e), min(c, lo + e)
    minimum = max(0, hi - c, -lo - c, (hi - lo + 1) // 2)
    conflict = []
    if left > right:
        conflict = [next((i for i, d in enumerate(residuals) if abs(d) > c + e), None)]
        if conflict[0] is None:
            conflict = [residuals.index(lo), residuals.index(hi)]
    return dict(interval=[left, right] if left <= right else None, minimum=minimum, conflict=conflict)


def resolve(record, request):
    from .replay import canonical

    plan = record["plan"]
    if not plan.get("shared_offset"):
        raise ValueError("A shared-offset comparison is required")
    predictions = {i: (z, z) for i, z in plan["observed"]}
    predictions.update({i: (a, b) for i, a, b in plan["differences"]})
    readings = request["readings"]
    c, e = request["offset"], request["error"]
    if (
        set(request) - {"measurement", "readings", "offset", "error", "result"}
        or request["measurement"] != record["digest"]
        or any(type(v) is not int or not 0 <= v <= 10**9 for v in (c, e))
        or not isinstance(readings, list)
        or not 1 <= len(readings) <= 32
        or any(
            not isinstance(row, list)
            or len(row) != 2
            or type(row[0]) is not int
            or row[0] not in predictions
            or type(row[1]) is not int
            or abs(row[1]) > 10**9
            for row in readings
        )
    ):
        raise ValueError("Invalid run, label or measurement digest")
    result = {
        name: fit([z - predictions[i][j] for i, z in readings], c, e) for j, name in enumerate(("A", "B"))
    }
    if "result" in request and canonical(request["result"]) != canonical(result):
        raise ValueError("Saved fit differs from the calculation")
    return result


def proof(record, request, result):
    c, e = request["offset"], request["error"]
    readings = request["readings"]

    def literal(rows):
        return "[" + ", ".join(f"({i}, {z})" for i, z in rows) + "]"

    script = (
        record["source"]
        + f"""
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
def runData : List (Nat × Int) := {literal(readings)}

def accepts (m : Nat → Int) (rows : List (Nat × Int)) (u e : Int) : Prop :=
  0 ≤ e ∧ -({c} : Int) ≤ u ∧ u ≤ {c} ∧ ∀ p ∈ rows, fits (m p.1 + u) e p.2
"""
    )
    names = []
    for name in ("A", "B"):
        model = "model" + name
        item = result[name]
        bounds = item["interval"]
        limit = item["minimum"]
        predicate = f"({bounds[0]} : Int) ≤ u ∧ u ≤ ({bounds[1]})" if bounds else "False"
        # A concrete offset at the claimed minimum witnesses every larger tolerance.
        table = record["plan"]
        values = {i: z for i, z in table["observed"]}
        values.update({i: a if name == "A" else b for i, a, b in table["differences"]})
        witness = max(-c, max(z - values[i] for i, z in readings) - limit)
        script += f"""
theorem offsets{name} (u : Int) : accepts {model} runData u {e} ↔ {predicate} := by
  simp [accepts,runData,fits,{model}] <;> omega

theorem threshold{name} (r : Int) : (∃ u, accepts {model} runData u r) ↔ {limit} ≤ r := by
  constructor
  · rintro ⟨u,h⟩
    simp [accepts,runData,fits,{model}] at h
    omega
  · intro h
    exact ⟨{witness}, by simp [accepts,runData,fits,{model}] <;> omega⟩
"""
        names.extend(["offsets" + name, "threshold" + name])
        if item["conflict"]:
            rows = [readings[j] for j in item["conflict"]]
            script += f"""
theorem conflict{name} :
    (∀ p ∈ ({literal(rows)} : List (Nat × Int)), p ∈ runData) ∧
    (¬ ∃ u, accepts {model} {literal(rows)} u {e}) := by
  refine ⟨by decide +kernel, ?_⟩
  rintro ⟨u,h⟩
  simp [accepts,fits,{model}] at h
  omega
"""
            names.append("conflict" + name)
            if len(rows) == 2:
                script += f"""
theorem everySingle{name} : ∀ p ∈ runData, ∃ u, accepts {model} [p] u {e} := by
  intro p hp
  refine ⟨max (-({c} : Int)) (p.2 - {model} p.1 - {e}), ?_⟩
  simp only [runData, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with {" | ".join(["rfl"]*len(readings))} <;> simp [accepts,fits,{model}] <;> omega
"""
                names.append("everySingle" + name)
    return script, names


def sensitivity(residuals, c, e):
    """Enumerate all minimum omission sets with one witnessing offset per set."""
    witnesses = {}
    for u in sorted({-c, *(r - e for r in residuals)}):
        if -c <= u <= c:
            lines = tuple(i for i, r in enumerate(residuals, 2) if abs(r - u) > e)
            witnesses.setdefault(lines, u)
    minimum = min(map(len, witnesses))
    options = [dict(lines=list(lines), offset=u) for lines, u in witnesses.items() if len(lines) == minimum]
    return dict(minimum=minimum, options=options)
