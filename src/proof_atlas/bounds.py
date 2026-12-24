"""Generate an article and Lean statements from closed intervals and linear tests."""

from fractions import Fraction
import gzip
import json
import operator
from pathlib import Path
import re
import tempfile

from .lean import compile_theorem
from .starter import build, render
from .tracing import source_routes

RELATIONS = {
    ">=": ("≥", operator.ge),
    ">": (">", operator.gt),
    "<=": ("≤", operator.le),
    "<": ("<", operator.lt),
}
FIELD = """{α : Type} [Lean.Grind.Field α] [LE α] [LT α]
    [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]"""


def number(text):
    if not isinstance(text, str) or not re.fullmatch(r"-?[0-9]+(?:\.[0-9]+)?", text):
        raise ValueError("Supply exact decimal strings for interval arithmetic")
    return Fraction(text)


def decimal(value):
    """Render a finite decimal exactly, without binary floating point."""
    scale = 1
    denominator = value.denominator
    while denominator != 1:
        if denominator % 2 == 0:
            denominator //= 2
        elif denominator % 5 == 0:
            denominator //= 5
        else:
            raise ValueError("Expected a terminating decimal")
    while scale % value.denominator:
        scale *= 10
    digits = str(abs(int(value * scale))).zfill(len(str(scale)))
    places = len(str(scale)) - 1
    if places:
        digits = digits[:-places] + "." + digits[-places:]
    return ("-" if value < 0 else "") + digits


def literal(value):
    return f"({value})" if value < 0 else str(value)


def expression(weights, names, fmt):
    terms = []
    for weight, name in zip(weights, names, strict=True):
        if not weight:
            continue
        sign = (" - " if weight < 0 else " + ") if terms else ("-" if weight < 0 else "")
        coefficient = "" if abs(weight) == 1 else fmt(abs(weight)) + " * "
        terms.append(sign + coefficient + name)
    return "".join(terms)


def derive(inputs, test, index, unit):
    """Use the extremal endpoint tuple to decide which proposition to send to Lean."""
    if set(test) - {"weights", "relation", "threshold", "factor", "rounding", "approach", "decode"}:
        raise ValueError("Unknown interval test field")
    if not isinstance(test["weights"], list):
        raise ValueError("Weights must be a list")
    weights = [number(x) for x in test["weights"]]
    if len(weights) != len(inputs) or not any(weights):
        raise ValueError("Supply one weight per input and a nonzero expression")
    factor = number(test.get("factor", "1"))
    if factor < 0:
        raise ValueError("Negative width multiplier")
    relation = test["relation"]
    if relation not in RELATIONS:
        raise ValueError("Expected >, >=, < or <=")
    symbol, compare = RELATIONS[relation]
    threshold = number(test["threshold"])
    if "decode" in test and ("rounding" not in test or test["decode"] is not True):
        raise ValueError("Decimal decoding needs a rounding convention and decode=true")
    if "approach" in test and ("rounding" not in test or test["approach"] is not True):
        raise ValueError("An approach test needs a rounding convention and approach=true")
    if "rounding" in test:
        from .precision import derive as rounded

        return rounded(inputs, test, index, unit, weights, factor, threshold, symbol, compare)
    lower = relation.startswith(">")
    intervals = []
    corner = []
    for row, w in zip(inputs, weights, strict=True):
        center = number(row["center"])
        radius = number(row["radius"])
        if radius < 0:
            raise ValueError("Negative half-width")
        lo, hi = center - factor * radius, center + factor * radius
        intervals.append((lo, hi))
        corner.append(lo if (w >= 0) == lower else hi)
    extreme = sum(x * w for x, w in zip(corner, weights, strict=True))
    holds = compare(extreme, threshold)
    variables = [f"x{i}" for i in range(len(inputs))]
    names = " ".join(variables)
    conditions = [f"{literal(lo)} ≤ {x} ∧ {x} ≤ {literal(hi)}" for x, (lo, hi) in zip(variables, intervals)]
    lhs = expression(weights, variables, literal)
    target = f"{lhs} {symbol} {literal(threshold)}"
    name = ("guaranteed" if holds else "counterexample") + str(index)
    head = f"theorem {name} {FIELD}"
    if holds:
        hypotheses = "\n    ".join(
            f"({'h' if weights[i] else '_h'}{i} : {c})" for i, c in enumerate(conditions)
        )
        source = f"{head}\n    ({names} : α)\n    {hypotheses} :\n    {target} := by\n  grind\n"
        dependency = "Lean.Grind.Field"
    else:
        body = " ∧\n    ".join(f"({c})" for c in conditions)
        values = ", ".join(map(literal, corner))
        witness = " ∧ ".join(f"{x} = {literal(v)}" for x, v in zip(variables, corner, strict=True))
        source = (
            f"{head} :\n    ∃ {names} : α,\n    {body} ∧\n    {witness} ∧\n    ¬ ({target}) := by\n"
            f"  refine ⟨{values}, ?_⟩\n  grind\n"
        )
        dependency = "Exists.intro"
    labels = [row["label"] for row in inputs]
    formula = expression(weights, variables, decimal).replace(" * ", " × ")
    if weights == [-1, 1]:
        formula = f"{labels[1]} − {labels[0]}"
    comparison = f"{formula} {symbol} {test['threshold']} {unit}"
    direction = "minimum" if lower else "maximum"
    result = "Guaranteed" if holds else "Counterexample"
    if factor != 1:
        result += f" at {decimal(factor)}× width"
    picks = ", ".join(f"{x} = {decimal(v)}" for x, v in zip(variables, corner, strict=True))
    explanation = (
        "For the minimum, use the lower endpoint for positive weights and the upper endpoint for negative weights."
        if lower
        else "For the maximum, use the upper endpoint for positive weights and the lower endpoint for negative weights."
    )
    interpretation = (
        "Every combination in the stated intervals satisfies the inequality."
        if holds
        else "This allowed endpoint combination violates the proposed inequality."
    )
    alignment = [
        dict(lean=c, meaning=f"Allowed range for {label}")
        for c, label in zip(conditions, labels, strict=True)
    ]
    alignment.append(
        dict(lean=target, meaning="Required inequality" if holds else "Inequality negated by the witness")
    )
    statement = dict(
        id=name,
        kind="bound" if holds else "counterexample",
        number=str(len(inputs) + index + 1),
        title=f"{result} · {comparison}",
        text=f"Test whether {comparison} for all choices in the intervals below. {interpretation}",
        proof=f"{explanation} Taking {picks} gives a {direction} of {decimal(extreme)} {unit}.",
        table=dict(
            caption=f"Closed intervals in {unit}. Half-width multiplier {decimal(factor)}.",
            columns=["Input", "Lower", "Upper"],
            rows=[
                [f"{x} · {label}", decimal(lo), decimal(hi)]
                for x, label, (lo, hi) in zip(variables, labels, intervals, strict=True)
            ],
        ),
        assumptions="Each coordinate may take any value in its closed interval. No additional relations between coordinates are imposed.",
        scope=(
            "Lean checks the universal bound"
            if holds
            else "Lean checks existence of the stated counterexample"
        )
        + " over fields satisfying the listed linear order and arithmetic laws. The units and source interpretation are editorial.",
        limit="This calculation gives no probability, confidence level or causal explanation.",
        rests_on=[f"input{i}" for i in range(len(inputs))],
        alignment=alignment,
    )
    return statement, source, dependency


def generate(spec, *, records=None, lean="lean"):
    """Build new proofs, or verify that the supplied archive matches generated Lean source."""
    inputs = spec["inputs"]
    unit = spec["unit"]
    if set(spec) - {"inputs", "tests", "name", "unit", "key", "question", "lead", "nearest_grid"} or any(
        set(row) - {"label", "context", "center", "radius", "source"} for row in inputs
    ):
        raise ValueError("Unknown interval specification field")
    if not inputs or not spec["tests"] or not isinstance(unit, str) or not unit.strip():
        raise ValueError("Inputs, units and tests are required")
    if any(not isinstance(row["label"], str) or not row["label"].strip() for row in inputs):
        raise ValueError("Expected nonempty input labels")
    if len({r["label"] for r in inputs}) != len(inputs):
        raise ValueError("Repeated input label")
    statements = []
    for i, row in enumerate(inputs):
        item = dict(
            id=f"input{i}",
            kind="observation",
            number=str(i + 1),
            title=row["label"],
            text=f"Input x{i} uses {row['center']} ± {row['radius']} {unit}.",
            evidence=row["context"],
            limit="The half-width defines a comparison interval here. It is not a guaranteed bound on a physical quantity.",
        )
        if "source" in row:
            src = row["source"]
            item.update(source=src, locator=src["locator"], page=src["page"])
        statements.append(item)
    formal = {}
    tests = []
    if "nearest_grid" in spec:
        from .printed_band import nearest_rule, use_nearest

        if spec["nearest_grid"] is not True or not all(t.get("decode") is True for t in spec["tests"]):
            raise ValueError("Nearest grid comparisons require decode=true on every test")
        tests.append(nearest_rule(len(inputs)))
    for i, test in enumerate(spec["tests"], start=len(tests)):
        item = derive(inputs, test, i, unit)
        if "nearest_grid" in spec:
            item = use_nearest(item[0], item[1], i)
        tests.append(item)
    if "nearest_grid" in spec and records is None:
        from .local_modules import compile_project

        sources = {}
        requests = {}
        for i, (statement, source, dependency) in enumerate(tests):
            module = f"Interval{i}"
            sources[module] = source
            requests[module] = {statement["id"]: (dependency, [a["lean"] for a in statement["alignment"]])}
        compiled = compile_project(sources, requests, {}, lean)
        records = {name: r for group in compiled.values() for name, r in group.items()}
    for i, (statement, source, dependency) in enumerate(tests):
        name = statement["id"]
        spans = [a["lean"] for a in statement["alignment"]]
        if records is None:
            with tempfile.TemporaryDirectory() as tmp:
                file = Path(tmp) / f"Interval{i}.lean"
                file.write_text(source)
                record = compile_theorem(file, name, dependency, lean=lean, spans=spans)
        else:
            if name not in records:
                raise ValueError("Missing archived theorem for interval test")
            record = records[name]
        packet = record["packet"]
        if (
            packet["lean"] != source.strip()
            or packet["name"] != name
            or record["dep"] != dependency
            or record["source"] != source + f"\n#print axioms {name}\n"
            or packet["trace"]["spans"] != spans
        ):
            raise ValueError("Archived theorem differs from the generated interval test")
        formal[name] = record
        statements.append(statement)
    paper = dict(
        bounds=spec,
        name=spec["name"],
        key=spec["key"],
        file="intervals.tex",
        question=spec["question"],
        lead=spec["lead"],
        groups=[
            [0, "Reported inputs", spec["lead"]],
            [len(inputs), "Interval tests", "Inspect the limiting endpoints before judging each claim."],
        ],
        start=len(inputs),
        statements=statements,
    )
    return paper, formal


def edition(spec, out, *, records=None, lean="lean"):
    paper, formal = generate(spec, records=records, lean=lean)
    build(paper, out, formal=formal)


def check_edition(root, spec, terms, book):
    """Regenerate the proposed statements and Lean source from exact inputs, without running Lean."""
    records = {}
    for i, term in enumerate(terms):
        packet = json.loads(gzip.decompress((root / f"terms/{i}.gz").read_bytes()))
        records[term["name"]] = dict(
            packet=packet, source=(root / "lean" / f"Interval{i}.lean").read_text(), dep=term["dep"]
        )
    paper, _ = generate(spec, records=records)
    statements = paper["statements"]
    if len(terms) != len(statements) - len(spec["inputs"]) or len(book["claims"]) != len(statements):
        raise ValueError("Interval test count mismatch")
    place = {s["id"]: i for i, s in enumerate(statements)}
    for j, (s, c) in enumerate(zip(statements, book["claims"], strict=True)):
        i = j - len(spec["inputs"])
        ids = [] if i < 0 else [i]
        routes = None
        if i >= 0:
            t = terms[i]
            if (
                t["name"] != s["id"]
                or t["module"] != f"Interval{i}"
                or t["scope"] != s["scope"]
                or t["title"] != s["title"]
            ):
                raise ValueError("Wrong theorem for interval comparison")
            routes = source_routes(records[t["name"]]["packet"])
        if spec.get("nearest_grid") and i > 0:
            route = terms[i]["path"]
            if (
                not route.startswith("value/")
                or terms[i]["links"]["value"].get("0") != route[5:]
                or "0" in terms[i]["links"]["type"]
                or str(len(spec["inputs"])) not in c["cites"]
            ):
                raise ValueError("Missing nearest-grid rule citation")
        expected = render(s, ids, paper, place, routes)
        if (
            c["ids"] != ids
            or c["id"] != s["id"]
            or c["title"] != s["title"]
            or (root / f"read/0-{j}.html").read_text() != expected
        ):
            raise ValueError(f"Interval statement {j} differs from its inputs")
