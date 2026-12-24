"""Generate a conditional two-reading audit from exact manuscript tokens."""

import hashlib
import re

from .bounds import FIELD, decimal, literal, number

FIELDS = ("first", "second", "radius", "upper", "lower")


def extract(spec, statements, claim):
    keys = (*FIELDS, "drift") if "drift" in spec else FIELDS
    if set(spec) != set(keys) | {"unit", "suffix"}:
        raise ValueError("Expected measurement selectors, unit and suffix")
    suffix = spec["suffix"]
    if (
        not isinstance(suffix, str)
        or not isinstance(spec["unit"], str)
        or not spec["unit"].strip()
        or not suffix.strip()
        or suffix[0] in "0123456789."
    ):
        raise ValueError("Supply the printed unit suffix and its display label")
    values = {}
    refs = {}
    for key in keys:
        if (
            not isinstance(spec[key], list)
            or len(spec[key]) != 2
            or not all(isinstance(v, str) for v in spec[key])
        ):
            raise ValueError(f"{key}: supply a statement ID and prefix")
        ref, prefix = spec[key]
        if not prefix or prefix[-1] in "+-0123456789.":
            raise ValueError("Start a numeric selection at a field boundary")
        if (key in ("upper", "lower")) != (ref == claim):
            raise ValueError("Select the two endpoint claims from the conclusion and inputs from premises")
        excerpt = statements[ref]["excerpt"]
        matches = re.findall(re.escape(prefix) + r"(-?[0-9]+(?:\.[0-9]+)?)" + re.escape(suffix), excerpt)
        if len(matches) != 1:
            raise ValueError(f"{key}: expected one exact measurement in {ref}")
        refs[key] = ref
        values[key] = number(matches[0])
    if values["radius"] < 0 or values.get("drift", 0) < 0:
        raise ValueError("Negative error bound")
    return values, refs


def measurement_conditions(a, b, r):
    return [
        f"x + e = {literal(a)}",
        f"y + f = {literal(b)}",
        f"{literal(-r)} ≤ e ∧ e ≤ {literal(r)}",
        f"{literal(-r)} ≤ f ∧ f ≤ {literal(r)}",
    ]


def drift_condition(d):
    return f"{literal(-d)} ≤ f - e ∧ f - e ≤ {literal(d)}"


def condition_sources(statement, statements):
    values, refs = extract(statement["measurement"], statements, statement["id"])
    spans = measurement_conditions(values["first"], values["second"], values["radius"])
    keys = ["first", "second", "radius", "radius"]
    if "drift" in values:
        spans.append(drift_condition(values["drift"]))
        keys.append("drift")
    return {span: refs[key] for span, key in zip(spans, keys, strict=True)}


def derive(statement, statements, index):
    spec = statement["measurement"]
    values, refs = extract(spec, statements, statement["id"])
    a, b, r, upper, lower = (values[k] for k in FIELDS)
    x, y = a + r, b - r
    passed = [x <= upper, lower <= y, x < y]
    unit = spec["unit"]
    labels = ["First upper bound", "Second lower bound", "Strict increase"]
    checks = [f"x ≤ {literal(upper)}", f"{literal(lower)} ≤ y", "x < y"]
    conditions = measurement_conditions(a, b, r)
    inputs = ["First reading", "Second reading", "Error on the first reading", "Error on the second reading"]
    if "drift" in values:
        return drift_result(index, values, refs, unit, conditions, inputs, checks, labels)
    target = " ∧ ".join(c for c, ok in zip(checks, passed) if ok)
    witness_vars = "u v g h" if any(passed) else "x y e f"
    rename = str.maketrans("xyef", "uvgh") if any(passed) else {}
    rejected = [f"¬ ({c.translate(rename)})" for c, ok in zip(checks, passed) if not ok]
    name = f"measurement{index}"
    head = f"theorem {name} {FIELD}"
    alignment = []
    for c, label, key in zip(conditions, inputs, ["first", "second", "radius", "radius"], strict=True):
        entry = dict(lean=c, meaning=label)
        if all(passed):
            entry["premises"] = [refs[key]]
        alignment.append(entry)
    for c, ok, label in zip(checks, passed, labels, strict=True):
        alignment.append(
            dict(
                lean=c if ok else c.translate(rename),
                meaning=label + (" · guaranteed" if ok else " · negated at the witness"),
            )
        )
    if all(passed):
        hyps = "\n    ".join(f"(h{i} : {c})" for i, c in enumerate(conditions))
        source = f"{head}\n    (x y e f : α)\n    {hyps} :\n    {target} := by\n  grind\n"
        dependency = "Lean.Grind.Field"
    else:
        vals = ", ".join(literal(v) for v in (x, y, -r, r))
        body = [f"({c.translate(rename)})" for c in conditions]
        body.extend([f"{witness_vars[0]} = {literal(x)}", f"{witness_vars[2]} = {literal(y)}", *rejected])
        witness = f"∃ {witness_vars} : α,\n      " + " ∧\n      ".join(body)
        proof = f"refine ⟨{vals}, ?_⟩\n  grind"
        if any(passed):
            hyps = " →\n      ".join(f"({c})" for c in conditions)
            source = (
                f"{head} :\n    (∀ x y e f : α,\n      {hyps} →\n      {target}) ∧\n    ({witness}) := by\n"
                f"  constructor\n  · intro x y e f h0 h1 h2 h3\n    grind\n  {proof}\n"
            )
        else:
            source = f"{head} :\n    {witness} := by\n  {proof}\n"
        dependency = "Exists.intro"
    displayed = [f"x ≤ {decimal(upper)}", f"y ≥ {decimal(lower)}", "x < y"]
    outcome = (
        "The readings force a strict increase."
        if passed[2]
        else "The readings allow the second value to be no higher than the first."
    )
    proof_text = (
        f"The largest possible first value is {decimal(a)} + {decimal(r)} = {decimal(x)} {unit}. "
        f"The smallest second value is {decimal(b)} − {decimal(r)} = {decimal(y)} {unit}. "
        f"The minimum change is {decimal(y-x)} {unit}. "
        f"Errors of {decimal(-r)} and {decimal(r)} {unit} attain these endpoints together."
    )
    fields = dict(
        title="What follows from the reported error bound?",
        kind="inference",
        text=outcome,
        assumptions=(
            f"Each reading equals the true value plus a signed error between {decimal(-r)} and {decimal(r)} {unit}. "
            "All pairs of errors within these bounds are allowed."
        ),
        scope="Lean checks the listed guarantees and any counterexample over fields with the stated order and arithmetic laws.",
        limit="The unit, interpretation of the manuscript and calibration assumptions require separate review.",
        proof=proof_text,
        rests_on=list(dict.fromkeys(refs[k] for k in FIELDS[:3])),
        table=dict(
            caption=f"Claims in {unit}. Let x and y denote the first and second true values.",
            columns=["Claim", "Comparison", "Result"],
            rows=[
                [label, c, "Guaranteed" if ok else "Counterexample"]
                for label, c, ok in zip(labels, displayed, passed, strict=True)
            ],
        ),
        alignment=alignment,
        formal=dict(
            module=f"Measurement{index}",
            name=name,
            dependency=dependency,
            sha256=hashlib.sha256(source.encode()).hexdigest(),
        ),
    )
    return fields, source


def drift_result(index, values, refs, unit, conditions, inputs, checks, labels):
    """Certify the minimum and both marginal extrema, possibly at different pairs."""
    a, b, r, upper, lower, d = (values[k] for k in (*FIELDS, "drift"))
    width = min(2 * r, d)
    minimum = b - a - width
    passed = [a + r <= upper, lower <= b - r, minimum > 0]
    conditions = [*conditions, drift_condition(d)]
    inputs = [*inputs, "Bound on the change in signed error"]
    alignment = [dict(lean=c, meaning=label) for c, label in zip(conditions, inputs, strict=True)]
    bound = f"{literal(minimum)} ≤ y - x"
    # Disambiguate a lower endpoint such as "1 ≤ y" inside "1 ≤ y - x".
    if passed[1] and checks[1] in bound:
        bound = f"{literal(minimum)} ≤ (y - x)"
    alignment.append(dict(lean=bound, meaning="Lower bound on the change"))
    conclusions = [bound] + [c for c, ok in zip(checks, passed) if ok]
    hyps = " →\n      ".join(f"({c})" for c in conditions)
    clauses = ["(∀ x y e f : α,\n      " + hyps + " →\n      " + " ∧ ".join(conclusions) + ")"]
    steps = ["  constructor", "  · intro x y e f h0 h1 h2 h3 h4", "    grind", "  constructor"]
    pairs = []
    for i, (names, e, f) in enumerate([("uvgh", -r, -r + width), ("pqjk", r - width, r)]):
        x, y = a - e, b - f
        pairs.append(f"({decimal(x)}, {decimal(y)})")
        rename = str.maketrans("xyef", names)
        body = [f"({c.translate(rename)})" for c in conditions]
        equality = f"{names[1]} - {names[0]} = {literal(minimum)}"
        body.extend([f"{names[0]} = {literal(x)}", f"{names[1]} = {literal(y)}", equality])
        alignment.append(dict(lean=equality, meaning=f"Pair {i+1} attains the minimum"))
        for j in [0, 2] if i == 0 else [1]:
            test = checks[j] if passed[j] else checks[j].translate(rename)
            if not passed[j]:
                body.append(f"¬ ({test})")
            alignment.append(
                dict(
                    lean=test,
                    meaning=labels[j] + (" · guaranteed" if passed[j] else f" · negated at pair {i+1}"),
                )
            )
        clauses.append("(∃ " + " ".join(names) + " : α,\n      " + " ∧\n      ".join(body) + ")")
        vals = ", ".join(literal(v) for v in (x, y, e, f))
        steps.extend([f"  · refine ⟨{vals}, ?_⟩", "    grind"])
    name = f"measurement{index}"
    source = (
        f"theorem {name} {FIELD} :\n    " + " ∧\n    ".join(clauses) + " := by\n" + "\n".join(steps) + "\n"
    )
    proof = (
        f"The true change is the observed change minus the change in signed error. "
        f"The error can increase by at most the smaller of {decimal(2*r)} and {decimal(d)} {unit}. "
        f"The minimum change is {decimal(minimum)} {unit}. "
        f"Pair 1 {pairs[0]} has the largest first value. Pair 2 {pairs[1]} has the smallest second value. "
        "Both pairs attain the minimum change."
    )
    if d == 0:
        proof = "The same offset cancels when subtracting the readings. " + proof
    return (
        dict(
            title="Can a change in measurement error explain the difference?",
            kind="inference",
            text=(
                "Every allowed pair shows a strict increase."
                if passed[2]
                else "A strict increase is not guaranteed."
            ),
            assumptions=(
                f"Each reading equals the true value plus a signed error of magnitude at most {decimal(r)} {unit}. "
                f"The two signed errors differ by at most {decimal(d)} {unit}. All pairs meeting both limits are allowed."
            ),
            scope="Lean checks the minimum change, two attaining pairs and each guarantee or counterexample.",
            limit="The interpretation of the measurements and both error limits require independent evidence.",
            challenge="Can we combine the largest first value with the smallest second value?",
            answer=(
                f"No. Those extremes require an error change of {decimal(2*r)} {unit}, above the allowed {decimal(d)} {unit}."
                if d < 2 * r
                else f"Yes. The error change of {decimal(2*r)} {unit} is allowed. The two pairs coincide."
            ),
            proof=proof,
            rests_on=list(dict.fromkeys(refs[k] for k in ("first", "second", "radius", "drift"))),
            table=dict(
                caption=f"True values x and y in {unit}, in observation order.",
                columns=["Claim", "Comparison", "Result"],
                rows=[
                    [label, test, "Guaranteed" if ok else f"Counterexample · pair {pair}"]
                    for label, test, ok, pair in zip(
                        labels,
                        [f"x ≤ {decimal(upper)}", f"y ≥ {decimal(lower)}", "x < y"],
                        passed,
                        [1, 2, 1],
                        strict=True,
                    )
                ],
            ),
            alignment=alignment,
            formal=dict(
                module=f"Measurement{index}",
                name=name,
                dependency="Exists.intro",
                sha256=hashlib.sha256(source.encode()).hexdigest(),
            ),
        ),
        source,
    )
