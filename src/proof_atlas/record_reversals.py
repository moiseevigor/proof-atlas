"""Generate one checked proposition from literal records through the reversal bounds."""

from .record_rates import rate_prefix
from .reversals import clauses


def model_terms(key, data):
    size = len(data["cells"])
    high = data["high"]
    common = data["common"]
    rate = "weighted" if common else "pool"
    scale = data["scale"]
    declarations = [
        f"let {key}Scale : Nat := {scale}",
        f"let {key}High := {key}Scale * ({rate} {high}).1 / ({rate} {high}).2",
        f"let {key}Low := {key}Scale * ({rate} {1-high}).1 / ({rate} {1-high}).2",
        f"let {key}Help := fun (i : Nat) => if i % 2 == {high} then (readCell i).1 else (readCell i).2 - (readCell i).1",
        f"let {key}Back := fun (i : Nat) => (readCell i).2 - {key}Help i",
    ]
    denominator = "(readCell i).2 * weights.sum" if common else "(pool (i % 2)).2"
    weight = "weights[i / 2]?.getD 0" if common else "1"
    declarations += [
        f"let {key}Den := fun (i : Nat) => {denominator}",
        f"let {key}Mass := fun ({'i' if common else '_i'} : Nat) => {weight}",
        f"let {key}Unit := fun (i : Nat) => {key}Scale * ({key}Mass i) / {key}Den i",
    ]
    checks = [f"{key}High > {key}Low", f"{key}Scale > 0"]
    for g, label in [(high, "High"), (1 - high, "Low")]:
        checks.append(f"{key}{label} * ({rate} {g}).2 = {key}Scale * ({rate} {g}).1")
    checks.append(
        f"(∀ i ∈ List.range {size}, {key}Unit i * {key}Den i = {key}Scale * {key}Mass i ∧ {key}Den i > 0)"
    )
    names = [f"h{i}" for i in range(size)]
    harms = [f"b{i}" for i in range(size)]

    def dot(xs):
        return " + ".join(f"{key}Unit {i} * {x}" for i, x in enumerate(xs))

    def caps(xs, kind):
        return [f"{x} ≤ {key}{kind} {i}" for i, x in enumerate(xs)]

    moves = data["moves"]
    witness = caps(moves, "Help") + [
        " + ".join(map(str, moves)) + f" = {data['minimum']}",
        f"{key}High < {key}Low + ({dot(moves)})",
    ]
    cost = " + ".join(names + harms)
    bound = " → ".join(caps(names, "Help") + caps(harms, "Back"))
    safety = f"∀ {' '.join(names+harms)} : Nat, {bound} → {cost} < {data['minimum']} → {key}Low + ({dot(names)}) ≤ {key}High + ({dot(harms)})"
    return declarations, ["(" + " ∧ ".join(checks) + ")", "(" + " ∧ ".join(witness) + ")", f"({safety})"]


def theorem(models, index, table, raw):
    common = any(data["common"] for _, data in models)
    prefix, tests, links, headers, rows = rate_prefix(table, raw, f"reversals{index}", common, display=False)
    audit = [t["lean"] for t in tests]
    audit += [
        "used.eraseDups.length = csv.length - 1",
        "used.all (fun r => 0 < r && r < csv.length) = true",
        "used.length = csv.length - 1",
        "links.length = 2 * (table.length - 2)",
        f"links.length = {len(links)}",
    ]
    for i, (_, v) in enumerate(rows):
        for g in (0, 1):
            audit.append(f"verified {2*i+g} {v[2*g]} {v[2*g+1]} = true")
    claims = ["(" + " ∧\n      ".join(audit) + ")"]
    steps = ["  refine And.intro (by decide +kernel) ?_"]
    for i, (key, data) in enumerate(models):
        declarations, tests = model_terms(key, data)
        prefix += "".join("    " + s + "\n" for s in declarations)
        claims += tests
        numeric = clauses(data, key)[1][-1]
        high = data["high"]
        numeric = numeric.replace(key + "High", str(data["scores"][high])).replace(
            key + "Low", str(data["scores"][1 - high])
        )
        steps += ["  refine And.intro (by decide +kernel) ?_"] * 2
        if i + 1 < len(models):
            steps.append(f"  refine And.intro (by change {numeric}; intros; omega) ?_")
        else:
            steps.extend([f"  change {numeric}", "  intros", "  omega"])
    source = (
        "set_option maxHeartbeats 8000000\nset_option synthInstance.maxSize 4096\n\n"
        + prefix
        + "    "
        + " ∧\n    ".join(claims)
        + " := by\n"
        + "\n".join(steps)
        + "\n"
    )
    return source, claims
