"""Linear tests with separately rounded reported centers and half-widths."""

from fractions import Fraction

from .bounds import FIELD, decimal, expression, literal, number


def band(text, mode, *, width=False):
    v = number(text)
    step = Fraction(1, 2 * 10 ** len(text.partition(".")[2]))
    if width and v < 0:
        raise ValueError("Negative half-width")
    closed = mode == "closed" or int(text[-1]) % 2 == 0
    return (max(0, v - step) if width else v - step, v + step, closed)


def derive(inputs, test, index, unit, weights, factor, threshold, symbol, compare):
    mode = test["rounding"]
    if mode not in ("closed", "nearest-even"):
        raise ValueError("Expected closed or nearest-even reporting bands")
    lower = test["relation"].startswith(">")
    limits = []
    variables = []
    conditions = []
    alignment = []
    decoded = {}
    rows = []

    def condition(i, column, span, meaning):
        conditions.append(span)
        alignment.append(dict(lean=span, meaning=meaning, cell=[i + 1, column]))

    for i, (row, w) in enumerate(zip(inputs, weights, strict=True)):
        c, r, x = f"c{i}", f"r{i}", f"x{i}"
        variables.extend([c, r, x])
        label = row["label"]
        a, b, cc = band(row["center"], mode)
        d, e, rc = band(row["radius"], mode, width=True)
        for col, var, lo, hi, closed, role in ((1, c, a, b, cc, "center"), (2, r, d, e, rc, "half-width")):
            op = "≤" if closed else "<"
            span = f"{literal(lo)} {op} {var} ∧ {var} {op} {literal(hi)}"
            meaning = f"Reporting band for the {label} {role}"
            if test.get("decode"):
                from .printed_band import predicate

                text = row["center" if col == 1 else "radius"]
                span, decoded[len(conditions)] = predicate(text, mode, col == 2, var, index)
                meaning += f" printed as {text}"
            condition(i, col, span, meaning)
        scaled = r if factor == 1 else f"({literal(factor)} * {r})"
        condition(
            i,
            3,
            f"{c} - {scaled} ≤ {x} ∧ {x} ≤ {c} + {scaled}",
            f"Comparison interval around the unrounded {label} center",
        )
        sign = -1 if (w >= 0) == lower else 1
        limits.append((a if sign < 0 else b, e, sign, cc, rc))

        def shown(lo, hi, closed):
            return ("[" if closed else "(") + decimal(lo) + ", " + decimal(hi) + ("]" if closed else ")")

        rows.append([label, shown(a, b, cc), shown(d, e, rc), f"{c} ± {decimal(factor)} × {r}"])

    def point(q):
        values = []
        for row, (c, r, sign, cc, rc) in zip(inputs, limits, strict=True):
            # Approach excluded endpoints from the displayed values.
            if not cc:
                c += q * (number(row["center"]) - c)
            if not rc:
                r += q * (number(row["radius"]) - r)
            values.extend([c, r, c + sign * factor * r])
        return values

    def total(values):
        return sum(w * x for w, x in zip(weights, values[2::3], strict=True))

    edge = total(point(0))
    loss = abs(total(point(1)) - edge)
    holds = compare(edge, threshold) or (edge == threshold and loss > 0)
    # A strict failure with positive slack admits an interior rational witness.
    q = Fraction(1)
    if not holds and loss:
        while compare(total(point(q)), threshold):
            q /= 2
    values = point(q)
    names = " ".join(variables)
    target = f"{expression(weights,variables[2::3],literal)} {symbol} {literal(threshold)}"
    alignment.append(
        dict(
            lean=target,
            meaning="Required inequality" if holds else "Inequality violated by the displayed choices",
        )
    )
    name = ("guaranteed" if holds else "counterexample") + str(index)
    head = f"theorem {name} {FIELD}"

    def binder(i):
        unused = not weights[i // 3] or (not factor and i % 3 == 1)
        return ("_h" if unused else "h") + str(i)

    if holds:

        hypotheses = "\n    ".join(f"({binder(i)} : {s})" for i, s in enumerate(conditions))
        source = f"{head}\n    ({names} : α)\n    {hypotheses} :\n    {target} := by\n  grind\n"
        dependency = "Lean.Grind.Field"
    else:
        body = " ∧\n    ".join(f"({s})" for s in conditions)
        picks = ", ".join(map(literal, values))
        witness = " ∧ ".join(f"{n} = {literal(v)}" for n, v in zip(variables, values, strict=True))
        source = f"{head} :\n    ∃ {names} : α,\n    {body} ∧\n    {witness} ∧\n    ¬ ({target}) := by\n  refine ⟨{picks}, ?_⟩\n  grind\n"
        dependency = "Exists.intro"
    formula = expression(weights, variables[2::3], decimal).replace(" * ", " × ")
    if weights == [-1, 1]:
        formula = inputs[1]["label"] + " − " + inputs[0]["label"]
    comparison = f"{formula} {symbol} {test['threshold']} {unit}"
    direction = "lower" if lower else "upper"
    rule = (
        "Both halfway values are included."
        if mode == "closed"
        else "A halfway value is allowed only if the last printed digit is even."
    )
    approach = "Subtract" if lower else "Add"
    costs = [
        abs(w)
        * (number(r["center"]) - band(r["center"], mode)[0] + factor * band(r["radius"], mode, width=True)[1])
        for r, w in zip(inputs, weights, strict=True)
    ]
    nominal = sum(number(r["center"]) * w for r, w in zip(inputs, weights, strict=True))
    proof = f"The weighted printed centers give {decimal(nominal)}. {approach} the weighted center tolerances and upper limits of the scaled half-widths, grouped by input ({' + '.join(map(decimal,costs))}). The {direction} limit is {decimal(edge)} {unit}. "
    proof += (
        "At least one contributing endpoint is excluded, so equality at this limit is impossible."
        if loss
        else "The contributing endpoints are allowed."
    )
    if not holds:
        proof += (
            " A violating choice is "
            + ", ".join(f"{n} = {decimal(v)}" for n, v in zip(variables, values, strict=True))
            + f". This gives {decimal(total(values))} {unit}."
        )
    statement = dict(
        id=name,
        kind="bound" if holds else "counterexample",
        number=str(len(inputs) + index + 1),
        title=f"{'Guaranteed' if holds else 'Counterexample'} · {mode} · {comparison}",
        text=f"Does {comparison} hold for every allowed choice? Each printed center and half-width may differ from its underlying value by up to half a unit in its last printed place. {rule}",
        proof=proof,
        table=dict(
            caption=f"Reporting bands in {unit}. Square brackets include endpoints. Parentheses exclude them.",
            columns=["Input", "Center c", "Half-width r", "Allowed x"],
            rows=rows,
        ),
        assumptions="Vary each underlying center and nonnegative half-width independently. Choose any x in its closed comparison interval. The test threshold is exact.",
        scope=(
            "Lean checks the inequality for every admissible triple per input."
            if holds
            else "Lean checks a simultaneous choice of centers, half-widths and values violating the inequality."
        ),
        limit="The reporting convention is hypothetical. Lean takes the generated bands as premises. This calculation gives no probability or physical bound.",
        rests_on=[f"input{i}" for i in range(len(inputs))],
        alignment=alignment,
    )
    if test.get("approach"):
        if not (edge == threshold and loss and len(test["relation"]) == 1):
            raise ValueError("Use the strict comparison at an excluded limit for an approach test")
        name = f"approach{index}"

        def interpolate(a, b):
            return literal(a) if a == b else f"({literal(a)} + {literal(b-a)} * q)"

        picks = ", ".join(interpolate(a, b) for a, b in zip(point(0), point(1), strict=True))
        equality = f"{expression(weights,variables[2::3],literal)} = {interpolate(edge,total(point(1)))}"
        body = " ∧\n    ".join(f"({s})" for s in conditions)
        source = (
            f"theorem {name} {FIELD}\n    (q : α) (hq : 0 < q ∧ q ≤ 1) :\n"
            f"    ∃ {names} : α,\n    {body} ∧\n    {equality} := by\n"
            f"  refine ⟨{picks}, ?_⟩\n  grind\n"
        )
        dependency = "Exists.intro"
        alignment[-1] = dict(lean=equality, meaning="Value attained for every allowed q")
        alignment.append(dict(lean="0 < q ∧ q ≤ 1", meaning="Positive approach parameter"))
        sign = "+" if lower else "−"
        statement.update(
            id=name,
            kind="bound",
            title=f"Approaching the {direction} limit · {decimal(edge)} {unit}",
            text=f"Can the expression get arbitrarily close to the limit? For every 0 < q ≤ 1, an allowed choice gives {formula} = {decimal(edge)} {sign} {decimal(loss)} × q. {rule}",
            proof=f"Keep the included limiting endpoints fixed. Move each excluded endpoint a fraction q of the way back to its printed value. Choose each x on the limiting side of its resulting interval. Halving q halves the distance to the limit. The choice q = 0 is excluded.",
            scope="Lean checks this family of admissible choices and the exact expression value for every stated q. The strict bound is a separate test.",
        )
    if decoded:
        from .printed_band import decode

        expansions = [(binder(i), decoded.get(i)) for i in range(len(conditions))]
        source = decode(source, index, names, expansions, not holds or bool(test.get("approach")))
        statement["limit"] = (
            "Lean reads the printed centers and half-widths as strings. The choice of reporting convention is hypothetical. PDF extraction, units and the interpretation of uncertainty remain outside the proof."
        )
        statement["assumptions"] += (
            " In each Lean band the first flag selects ties to even and the second marks a half-width."
            " For k decimal places, multiply the underlying value by 2 × 10ᵏ."
            " It must lie within one unit of twice the signed integer formed by removing the decimal point."
            " At an odd last digit, ties to even requires a distance strictly below one."
        )
        for row, raw in zip(rows, inputs, strict=True):
            for col, key in ((1, "center"), (2, "radius")):
                row[col] = raw[key] + " → " + row[col]
    return statement, source, dependency
