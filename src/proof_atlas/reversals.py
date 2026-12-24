"""Minimum fixed-total outcome reclassifications for a strict two-group reversal."""

from fractions import Fraction
from hashlib import sha256
from math import lcm

from .strata import parse_table


def minimum(rows, common):
    cells = [(v[j], v[j + 1]) for _, v in rows for j in (0, 2)]
    totals = [sum(n for _, n in cells[g::2]) for g in (0, 1)]
    weights = [v[1] + v[3] for _, v in rows]
    units = [
        Fraction(weights[i // 2], sum(totals) * n) if common else Fraction(1, totals[i % 2])
        for i, (_, n) in enumerate(cells)
    ]
    scale = lcm(*(x.denominator for x in units))
    coeff = [int(x * scale) for x in units]
    scores = [sum(coeff[i] * cells[i][0] for i in range(g, len(cells), 2)) for g in (0, 1)]
    if scores[0] == scores[1]:
        raise ValueError("A strict reversal requires an initially strict ordering")
    high = int(scores[0] < scores[1])
    gap = abs(scores[0] - scores[1])
    limits = [a if i % 2 == high else n - a for i, (a, n) in enumerate(cells)]
    moves = [0] * len(cells)
    remaining = gap
    # Prefer a single larger cell when per-outcome effects tie.
    for i in sorted(range(len(cells)), key=lambda i: (-coeff[i], -limits[i])):
        moves[i] = min(limits[i], remaining // coeff[i] + 1)
        remaining -= moves[i] * coeff[i]
        if remaining < 0:
            break
    if remaining >= 0:
        raise ValueError("No reversal within the fixed totals")
    return dict(
        cells=cells,
        totals=totals,
        weights=weights,
        common=common,
        scale=scale,
        coeff=coeff,
        scores=scores,
        high=high,
        limits=limits,
        moves=moves,
        gap=gap,
        minimum=sum(moves),
    )


def clauses(data, key):
    cells, coeff, limits, moves = (data[k] for k in ("cells", "coeff", "limits", "moves"))
    size = len(cells)
    higher = data["high"]
    scale = data["scale"]
    calibration = []
    for i, (_, n) in enumerate(cells):
        if data["common"]:
            denominator = n * sum(data["totals"])
            weight = data["weights"][i // 2]
        else:
            denominator = data["totals"][i % 2]
            weight = 1
        calibration.append(f"{coeff[i]} * {denominator} = {scale} * {weight}")

    def score(group):
        return " + ".join(f"{coeff[i]} * {cells[i][0]}" for i in range(group, size, 2))

    names = [f"h{i}" for i in range(size)]
    harms = [f"b{i}" for i in range(size)]
    bounds = [f"{var} ≤ {cap}" for var, cap in zip(names, limits, strict=True)]
    bounds += [f"{var} ≤ {n-cap}" for var, (_, n), cap in zip(harms, cells, limits, strict=True)]

    def dot(xs):
        return " + ".join(f"{c} * {x}" for c, x in zip(coeff, xs, strict=True))

    lower = f"{key}Low"
    upper = f"{key}High"
    lets = [f"let {upper} : Nat := {score(higher)}", f"let {lower} : Nat := {score(1-higher)}"]
    witness = " ∧ ".join(
        [f"{x} ≤ {c}" for x, c in zip(moves, limits, strict=True)]
        + [" + ".join(map(str, moves)) + f" = {data['minimum']}", f"{upper} < {lower} + ({dot(moves)})"]
    )
    cost = " + ".join(names + harms)
    bound = " → ".join(bounds)
    safety = f"∀ {' '.join(names+harms)} : Nat, {bound} → {cost} < {data['minimum']} → {lower} + ({dot(names)}) ≤ {upper} + ({dot(harms)})"
    return lets, [f"({upper} > {lower} ∧ " + " ∧ ".join(calibration) + ")", f"({witness})", f"({safety})"]


def theorem(models, index):
    lets = []
    claims = []
    for key, data in models:
        block, tests = clauses(data, key)
        lets += block
        claims += tests
    # Give the arithmetic tactics a fixed numeric goal. Lean checks the change by
    # reduction, and the same proof is produced with or without source markers.
    numeric = " ∧\n    ".join(claims)
    for key, data in models:
        high = data["high"]
        numeric = numeric.replace(key + "High", str(data["scores"][high]))
        numeric = numeric.replace(key + "Low", str(data["scores"][1 - high]))
    source = (
        f"set_option maxHeartbeats 4000000\n\ntheorem reversals{index} :\n    "
        + "\n    ".join(lets)
        + "\n    "
        + " ∧\n    ".join(claims)
        + " := by\n  change\n    "
        + numeric
        + "\n"
    )
    for i in range(len(models)):
        source += "  refine And.intro (by decide) ?_\n  refine And.intro (by decide) ?_\n"
        source += (
            "  refine And.intro (by intros; omega) ?_\n" if i + 1 < len(models) else "  intros\n  omega\n"
        )
    return source, claims


def derive(statement, statements, index, *, datasets=None):
    spec = statement["reversal"]
    if (
        not isinstance(spec, dict)
        or set(spec) - {"from_records"} != {"comparison", "methods"}
        or spec.get("from_records", True) is not True
    ):
        raise ValueError("Select a comparison and reversal methods")
    ref = spec["comparison"]
    methods = spec["methods"]
    target = statements[ref]
    if (
        ref == statement["id"]
        or not target.get("from_records")
        or methods not in (["pooled"], ["common"], ["pooled", "common"])
        or ("common" in methods and not target.get("standardize"))
    ):
        raise ValueError("Select pooled or common rates from a matching record comparison")
    headers, rows = parse_table(statements[target["strata"]]["excerpt"])
    models = [(key, minimum(rows, key == "common")) for key in methods]
    linked = spec.get("from_records")
    if linked:
        from .record_reversals import theorem as record_theorem

        records = statements[target["strata"]]
        if not datasets or "frequencies" not in records:
            raise ValueError("Reversal requires the original frequency records")
        source, (audit, *claims) = record_theorem(
            models, index, records, datasets[records["frequencies"]["file"]]
        )
    else:
        source, claims = theorem(models, index)
    table = []
    alignment = []
    witnesses = []
    for i, (key, data) in enumerate(models):
        title = "Pooled" if key == "pooled" else "Common weights"
        high = data["high"]
        direction = f"{headers[1+high]} > {headers[2-high]}"
        changes = []
        for j, count in enumerate(data["moves"]):
            if count:
                before = data["cells"][j][0]
                after = before - count if j % 2 == high else before + count
                changes.append(f"{rows[j//2][0]} · {headers[j%2+1]} {before} → {after}")
        table.append([title, direction, ", ".join(changes), str(data["minimum"])])
        meanings = [
            "Original order and positive scaling of each rate increment",
            "Feasible changes giving the opposite strict order",
            "Every cheaper combination fails to reverse the order",
        ]
        for j, meaning in enumerate(meanings):
            alignment.append(
                dict(lean=claims[3 * i + j], meaning=title + " · " + meaning, cell=[i + 1, j + 1])
            )
        witnesses.append(
            dict(method=key, minimum=str(data["minimum"]), moves=list(map(str, data["moves"])), high=high)
        )
    if linked:
        alignment.append(
            dict(lean=audit, meaning="Check the record labels, coverage and every printed count")
        )
    return (
        dict(
            title="How many outcomes would reverse the order?",
            kind="inference",
            text="Hold every group total in each row fixed. One change switches one observation between the two outcomes. Changes can occur in any combination of rows and groups. A tie does not count as a reversal.",
            table=dict(
                caption="Each row is a separate hypothetical experiment. The example changes numerators. Select the minimum to inspect the lower bound.",
                columns=["Method", "Original", "One reversal", "Minimum changes"],
                rows=table,
            ),
            proof="Each switch that closes the gap has a fixed effect. For pooling it is one divided by its group total. For common weights it is the row’s share of all observations divided by the group total in that row. Use the largest effects first, up to the number of available observations. Exchanging a smaller effect for an available larger one cannot reduce progress. Stop only when the accumulated effect strictly exceeds the gap.",
            assumptions="No observation changes group or row. Each observation can switch at most once. Common weights are the combined row totals divided by the grand total.",
            scope=(
                "Lean reads the embedded CSV and table, checks the original rates and switch effects at an exact integer scale, and proves feasibility and the lower bound. The model assumes fixed totals. Index cells from zero across each row. h counts switches toward reversal and b counts switches away."
                if linked
                else "Lean checks the scaled integer comparison, a feasible reversal and a bound for every cheaper combination. The generator maps the recorded table to the coefficients. In row order, left column first, h counts switches toward reversal and b counts switches away. The subscript starts at zero."
            ),
            limit="This measures sensitivity under a chosen edit rule. It gives no evidence that any outcome was recorded incorrectly.",
            rests_on=[ref],
            alignment=alignment,
            reversal_examples=witnesses,
            formal=dict(
                name=f"reversals{index}",
                module=f"Reversals{index}",
                dependency="Nat",
                sha256=sha256(source.encode()).hexdigest(),
            ),
        ),
        source,
    )
