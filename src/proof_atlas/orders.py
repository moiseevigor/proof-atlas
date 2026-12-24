"""Check an author's explicit comparison separately from the wording it interprets."""

from fractions import Fraction
from itertools import groupby

from .strata import parse_table, weighted_products


def targets(rows):
    counts = [values for _, values in rows]
    totals = list(map(sum, zip(*counts)))
    weights = [b + d for a, b, c, d in counts]
    values = []
    for label, (a, b, c, d) in [*rows, ("Pooled", totals)]:
        values.append((label, Fraction(a, b), Fraction(c, d)))
    common = [
        sum(w * pair[col] for w, pair in zip(weights, values[:-1], strict=True)) / sum(weights)
        for col in (1, 2)
    ]
    values.append(("Common weights", *common))
    return [
        dict(label=label, left=str(x), right=str(y), sign="<" if x < y else ">" if x > y else "=")
        for label, x, y in values
    ]


def tables(source):
    """Offer only complete, contiguous pipe tables accepted by the manuscript parser."""
    lines = enumerate(source.text.split("\n"), 1)
    for is_table, block in groupby(lines, lambda item: item[1].lstrip().startswith("|")):
        if not is_table:
            continue
        selected = list(block)
        excerpt = "\n".join(line for _, line in selected)
        try:
            headers, rows = parse_table(excerpt)
        except ValueError:
            continue
        yield dict(at=selected[0][0], excerpt=excerpt, headers=headers, results=targets(rows))


def comparison(spec, headers, rows, *, standardized, records):
    if not isinstance(spec, dict) or set(spec) != {"target", "sign"} or spec["sign"] not in ("<", "=", ">"):
        raise ValueError("Supply an order_claim target and sign")
    target, sign = spec["target"], spec["sign"]
    n = len(rows)
    if target == "each":
        indices = list(range(n))
        label = "Every row"
    elif target == "pooled":
        indices = [n]
        label = "Pooled"
    elif target == "common" and standardized:
        indices = [n + 1]
        label = "Common weights"
    elif type(target) is int and 0 <= target < n:
        indices = [target]
        label = f"Row {target+1} · {rows[target][0]}"
    else:
        raise ValueError("Use each, pooled, a row index or common with standardize")
    results = targets(rows)
    failures = [i for i in indices if results[i]["sign"] != sign]
    clauses = []
    for i in indices:
        if records:
            if i < n:
                left, right = f"readCell {2*i}", f"readCell {2*i+1}"
            else:
                fn = "pool" if i == n else "weighted"
                left, right = f"{fn} 0", f"{fn} 1"
            expr = f"cross ({left}) ({right})"
            lhs, rhs = f"({expr}).1", f"({expr}).2"
        else:
            lhs, rhs = products(rows, i)
        clauses.append(f"(let proposed{i} : Nat := {lhs}; proposed{i} {sign} {rhs})")
    proposition = " ∧ ".join(clauses)
    span = f"(¬ ({proposition}))" if failures else f"({proposition})"
    proposed = f"{label} · {headers[1]} {sign} {headers[2]}"
    verdict = "Refuted" if failures else "Confirmed"
    detail = "Every selected comparison holds."
    if failures or len(indices) == 1:
        row = results[failures[0] if failures else indices[0]]
        detail = f"{row['label']} · {row['left']} {row['sign']} {row['right']}."
    return dict(proposed=proposed, verdict=verdict, detail=detail), dict(
        lean=span, meaning=f"{verdict} · {proposed}", order_check=True
    )


def products(rows, i):
    """Cross products for a row, pooled totals or the common mix. A numerator may be symbolic."""
    n = len(rows)
    if i < n:
        a, b, c, d = map(str, rows[i][1])
    elif i == n:
        a, b, c, d = ["(" + " + ".join(str(v[k]) for _, v in rows) + ")" for k in range(4)]
    else:
        (a, b), (c, d) = weighted_products(rows)
    lhs, rhs = f"({a}) * ({d})", f"({c}) * ({b})"
    return lhs, rhs
