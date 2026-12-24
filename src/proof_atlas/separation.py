"""Sharp one-cell separation of two readings of the same count table."""

from math import floor
import hashlib

from .orders import comparison, products, targets
from .sensitivity import comparisons
from .strata import parse_table


def indices(spec, n):
    target = spec["target"]
    if target == "each":
        return range(n)
    return [{"pooled": n, "common": n + 1}.get(target, target)]


def holds(spec, results):
    return all(results[i]["sign"] == spec["sign"] for i in indices(spec, len(results) - 2))


def replace(rows, i, col, value):
    updated = [(name, list(values)) for name, values in rows]
    updated[i][1][col] = value
    return updated


def nearest(headers, rows, author, reader):
    """Integer endpoints on both sides of each possible affine sign change suffice."""
    best = None
    for i, (label, values) in enumerate(rows):
        for col in (0, 2):
            old, cap = values[col : col + 2]
            candidates = {0, cap, old}
            for _, root, _, _ in comparisons(rows, i, col):
                k = floor(root)
                candidates.update((k - 1, k, k + 1))
            for n in sorted(candidates, key=lambda x: (abs(x - old), x)):
                if not 0 <= n <= cap or (best and abs(n - old) >= best["distance"]):
                    continue
                results = targets(replace(rows, i, col, n))
                left, right = holds(author, results), holds(reader, results)
                if left != right:
                    best = dict(
                        row=label,
                        column=headers[1 + col // 2],
                        old=old,
                        new=n,
                        total=cap,
                        distance=abs(n - old),
                        author=left,
                        reader=right,
                        changed_row=results[i],
                        pooled=results[-2],
                        common=results[-1],
                        labels=headers[1:],
                    )
                    break
    return best


def formula(rows, spec):
    parts = []
    for i in indices(spec, len(rows)):
        left, right = products(rows, i)
        parts.append(f"(({left} : Nat) {spec['sign']} {right})")
    return "(" + " ∧ ".join(parts) + ")"


def describe(witness):
    if witness is None:
        return "No single numerator change separates these readings with the denominators fixed. Simultaneous changes are outside this check."
    a, b = ["holds" if witness[k] else "fails" for k in ("author", "reader")]
    row = witness["changed_row"]
    return (
        f"Change {witness['row']} · {witness['column']} from {witness['old']}/{witness['total']} to {witness['new']}/{witness['total']}. "
        f"In this row {witness['labels'][0]} and {witness['labels'][1]} now compare as {row['left']} {row['sign']} {row['right']}. "
        f"The author’s comparison {a} and the reader’s comparison {b}. "
        f"The smallest absolute change to one numerator is {witness['distance']}."
    )


def derive(statement, statements, index):
    spec = statement["separation"]
    if (
        not isinstance(spec, dict)
        or set(spec) != {"table", "author", "reader"}
        or spec["table"] == statement["id"]
    ):
        raise ValueError("Supply a separate table and two comparisons")
    ref = spec["table"]
    headers, rows = parse_table(statements[ref]["excerpt"])
    author, reader = spec["author"], spec["reader"]
    labels = [
        comparison(s, headers, rows, standardized=True, records=False)[0]["proposed"]
        for s in (author, reader)
    ]
    if author == reader or holds(author, targets(rows)) != holds(reader, targets(rows)):
        raise ValueError("Expected distinct readings with the same observed verdict")
    witness = nearest(headers, rows, author, reader)
    alignment = []

    def add(lean, meaning):
        alignment.append(dict(lean=lean, meaning=meaning))

    if witness:
        i = [label for label, _ in rows].index(witness["row"])
        col = 2 * headers[1:].index(witness["column"])
        changed = replace(rows, i, col, witness["new"])
        a, b = formula(changed, author), formula(changed, reader)
        old, new, cap, d = [witness[k] for k in ("old", "new", "total", "distance")]
        verdict = f"{a} ∧ ¬ {b}" if witness["author"] else f"¬ {a} ∧ {b}"
        add(
            f"(({new} : Nat) ≤ {cap} ∧ ({new} - {old} + ({old} - {new}) : Nat) = {d} ∧ {verdict})",
            "Feasible change and the two different verdicts",
        )
    for i, (label, values) in enumerate(rows):
        for col in (0, 2):
            n = f"n{2*i+col//2}"
            varied = replace(rows, i, col, n)
            old, cap = values[col : col + 2]
            constraint = f"{n} - {old} + ({old} - {n}) < {d} → " if witness else ""
            a, b = formula(varied, author), formula(varied, reader)
            add(
                f"(∀ {n} : Nat, {n} ≤ {cap} → {constraint}({a} ↔ {b}))",
                f"{label} · {headers[1+col//2]} · agreement for "
                + ("every smaller change" if witness else "every feasible count"),
            )
    name = f"separateReadings{index}"
    source = (
        f"theorem {name} :\n    "
        + " ∧\n    ".join(a["lean"] for a in alignment)
        + " := by\n  repeat' apply And.intro\n  all_goals omega\n"
    )
    return (
        dict(
            title="Can the readings come apart?",
            kind="inference",
            text=describe(witness),
            assumptions="Only one numerator varies. Its denominator and all other cells remain fixed.",
            proof=f"Author · {labels[0]}. Reader · {labels[1]}. Compare the two formulas by cross multiplication. Each difference is linear in the changed count. Check the integers on both sides of each equality and any exact tie.",
            scope="Lean checks the two verdicts for the displayed hypothetical change when one exists, and agreement for every smaller feasible change in each cell. With no witness it checks agreement throughout every single-cell range. Python transcribes the table.",
            limit="This is a hypothetical test of meaning. It supplies no evidence of a recording error or of which interpretation is faithful.",
            rests_on=[ref],
            separation_result=witness,
            alignment=alignment,
            formal=dict(
                name=name,
                module=f"Separation{index}",
                dependency="Nat",
                sha256=hashlib.sha256(source.encode()).hexdigest(),
            ),
        ),
        source,
    )
