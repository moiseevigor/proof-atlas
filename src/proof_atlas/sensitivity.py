"""One varying success count, fixed denominators, exact integer decision regions."""

from fractions import Fraction
import hashlib
from math import ceil, floor

from .strata import parse_table, weighted_products


def intervals(crossing, maximum):
    """The difference is strictly increasing with a unique rational root."""
    low = min(maximum, ceil(crossing) - 1)
    high = max(0, floor(crossing) + 1)
    tie = crossing.denominator == 1 and 0 <= crossing <= maximum
    return [
        (0, low) if low >= 0 else None,
        (int(crossing), int(crossing)) if tie else None,
        (high, maximum) if high <= maximum else None,
    ]


def describe(interval, maximum):
    if interval is None:
        return "Never", "False"
    a, b = interval
    if a == 0 and b == maximum:
        return f"0–{maximum}", "True"
    if a == b:
        return str(a), f"n = {a}"
    return f"{a}–{b}", f"n ≤ {b}" if a == 0 else f"{a} ≤ n"


def comparisons(rows, index, col):
    """Return each tie point and both denominator-cleared expressions, selected group first."""
    other = 2 - col
    counts = rows[index][1]
    maximum = counts[col + 1]
    local = Fraction(counts[other] * maximum, counts[other + 1])
    yield "within", local, f"n * {counts[other+1]}", f"{counts[other]} * {maximum}"

    totals = [sum(values) for values in zip(*(r for _, r in rows))]
    pooled = Fraction(totals[other] * totals[col + 1], totals[other + 1]) - (totals[col] - counts[col])
    variable = [(label, list(values)) for label, values in rows]
    variable[index][1][col] = "n"
    sums = ["(" + " + ".join(str(values[j]) for _, values in variable) + ")" for j in range(4)]
    yield "pooled", pooled, f"{sums[col]} * {sums[other+1]}", f"{sums[other]} * {sums[col+1]}"

    difference = sum(
        (v[1] + v[3]) * (Fraction(v[other], v[other + 1]) - Fraction(v[col], v[col + 1])) for _, v in rows
    )
    weighted = counts[col] + difference * maximum / (counts[1] + counts[3])
    products = weighted_products(variable)
    left, right = products[col // 2], products[other // 2]
    yield "weighted", weighted, f"({left[0]}) * ({right[1]})", f"({right[0]}) * ({left[1]})"


def derive(statement, statements, index):
    spec = statement["sensitivity"]
    if (
        not isinstance(spec, dict)
        or set(spec) != {"table", "row", "group"}
        or spec["table"] == statement["id"]
    ):
        raise ValueError("Select a separate table, row and group for sensitivity")
    ref = spec["table"]
    headers, rows = parse_table(statements[ref]["excerpt"])
    labels = [label for label, _ in rows]
    if spec["row"] not in labels or spec["group"] not in headers[1:]:
        raise ValueError("Unknown sensitivity row or group")
    i = labels.index(spec["row"])
    col = 2 * headers[1:].index(spec["group"])
    group = spec["group"]
    other = headers[2 - col // 2]
    recorded, maximum = rows[i][1][col : col + 2]
    names = [f"{headers[0]} {labels[i]}", "All rows combined", "Common weights"]
    alignment = [dict(lean=f"bound : n ≤ {maximum}", meaning="Feasible count")]
    lets = []
    claims = []
    table = []
    for label, (key, root, left, right) in zip(names, comparisons(rows, i, col), strict=True):
        lets.extend([f"let {key}A : Nat := {left}", f"let {key}B : Nat := {right}"])
        row = [label]
        for sign, interval in zip(["<", "=", ">"], intervals(root, maximum), strict=True):
            text, condition = describe(interval, maximum)
            row.append(text)
            test = f"({key}A {sign} {key}B ↔ {condition})"
            alignment.append(
                dict(
                    lean=test,
                    meaning=f"{label} · {group} {sign} {other}",
                    cell=[len(table) + 1, len(row) - 1],
                )
            )
            claims.append(test)
        table.append(row)
    name = f"sensitivity{index}"
    source = (
        f"theorem {name} (n : Nat) (bound : n ≤ {maximum}) :\n    "
        + "\n    ".join(lets)
        + "\n    "
        + " ∧\n    ".join(claims)
        + " := by\n  dsimp only\n  repeat' apply And.intro\n  all_goals grind\n"
    )
    weights = [v[1] + v[3] for _, v in rows]
    step = Fraction(weights[i], sum(weights) * maximum)
    return (
        dict(
            title="Which counts change the ordering?",
            kind="inference",
            text=f"Let n replace the recorded numerator {recorded} of {maximum} for {group} in {labels[i]}. Compare the {group} rate with the {other} rate for every integer from 0 to {maximum}.",
            table=dict(
                caption=f"Values of n for which the {group} rate is lower, equal or higher. Endpoints are included. Select a cell to inspect its Lean statement.",
                columns=["Comparison", "Lower", "Equal", "Higher"],
                rows=table,
            ),
            proof=f"One additional success raises the selected row rate by 1/{maximum}. For the pooled rate the increment is 1/{sum(v[col+1] for _,v in rows)}. With common weights, multiply the row increment by its share {weights[i]}/{sum(weights)} to get {step}. Each rate increases with n while the comparison group stays fixed.",
            assumptions="Only the split between the two outcomes in this cell varies. All denominators and other cells stay fixed. Common weights use the combined row totals.",
            scope="Lean checks all nine equivalences after clearing denominators. The generator selects the counts and constructs the cross products. A is the selected group and B the other group in each pair of Lean expressions.",
            limit="The hypothetical counts describe sensitivity. They supply no evidence of errors in the recorded data.",
            rests_on=[ref],
            alignment=alignment,
            formal=dict(
                module=f"Sensitivity{index}",
                name=name,
                dependency="Nat",
                sha256=hashlib.sha256(source.encode()).hexdigest(),
            ),
        ),
        source,
    )
