"""Compare two observed fractions within each stratum and after pooling."""

import hashlib
from fractions import Fraction
import re


def parse_table(excerpt):
    """Read a deliberately narrow three-column Markdown count table."""
    rows = []
    for line in excerpt.splitlines():
        cells = [c.strip() for c in line.strip().split("|")]
        if len(cells) != 5 or cells[0] or cells[-1] or not all(cells[1:-1]):
            raise ValueError("Expected three pipe-delimited columns")
        rows.append(cells[1:-1])
    if len(rows) < 4 or not all(re.fullmatch(r":?-{3,}:?", c) for c in rows[1]):
        raise ValueError("Supply a header, separator and at least two strata")
    if len(set(rows[0])) != 3 or len({r[0] for r in rows[2:]}) != len(rows) - 2:
        raise ValueError("Use distinct column names and distinct strata")
    parsed = []
    for label, left, right in rows[2:]:
        counts = []
        for cell in (left, right):
            if not re.fullmatch(r"[0-9]+/[0-9]+", cell):
                raise ValueError("Use count/total for every observation")
            n, d = map(int, cell.split("/"))
            if not 0 <= n <= d or d == 0:
                raise ValueError("Expected a positive total and a count within it")
            counts.extend([n, d])
        parsed.append((label, counts))
    return rows[0], parsed


def weighted_products(rows):
    """Clear each column's denominators. A numerator may be a Lean variable."""
    expressions = []
    for col in (0, 2):
        terms = []
        denominators = [str(counts[col + 1]) for _, counts in rows]
        for j, (_, counts) in enumerate(rows):
            others = " * ".join(denominators[:j] + denominators[j + 1 :])
            terms.append(f"{counts[col]} * ({counts[1]} + {counts[3]}) * ({others})")
        expressions.append((" + ".join(terms), " * ".join(denominators)))
    return expressions


def standardize(rows):
    """Use the combined denominator of each stratum as a common weight."""
    weights = [b + d for _, (_, b, _, d) in rows]
    total = sum(weights)
    values = [
        sum(
            Fraction(counts[col], counts[col + 1]) * weight
            for (_, counts), weight in zip(rows, weights, strict=True)
        )
        / total
        for col in (0, 2)
    ]
    expressions = weighted_products(rows)
    sign = ">" if values[0] > values[1] else "<" if values[0] < values[1] else "="
    spans = []
    for i, ((numerator, denominator), value) in enumerate(zip(expressions, values, strict=True)):
        spans.append(
            f"(let weighted{i} : Nat := {numerator}; weighted{i} * {value.denominator} = {value.numerator} * {total} * ({denominator}))"
        )
    spans.append(
        f"({values[0].numerator} : Nat) * {values[1].denominator} {sign} {values[1].numerator} * {values[0].denominator}"
    )
    return weights, values, sign, spans


def derive(statement, statements, index, *, datasets=None):
    ref = statement["strata"]
    if not isinstance(ref, str) or ref == statement["id"]:
        raise ValueError("Name the separate statement containing the table")
    headers, rows = parse_table(statements[ref]["excerpt"])
    totals = [sum(col) for col in zip(*(counts for _, counts in rows))]
    results = []
    spans = []
    signs = []
    for i, (label, counts) in enumerate([*rows, ("All rows combined", totals)]):
        a, b, c, d = counts
        sign = ">" if a * d > c * b else "<" if a * d < c * b else "="
        signs.append(sign)
        results.append([label, f"{a}/{b}", f"{c}/{d}", sign])
        if i < len(rows):
            terms = list(map(str, counts))
        else:
            terms = ["(" + " + ".join(str(values[k]) for _, values in rows) + ")" for k in range(4)]
        left, total_left, right, total_right = terms
        # Row-local names keep equal counts in distinct source positions.
        test = f"(let count{i} : Nat := {left}; count{i} * {total_right} {sign} {right} * {total_left})"
        spans.append(dict(lean=test, meaning=f"{label} · {headers[1]} {sign} {headers[2]}"))
    reversal = all(s == signs[0] for s in signs[:-1]) and {signs[0], signs[-1]} == {"<", ">"}
    standardized = statement.get("standardize", False)
    if type(standardized) is not bool:
        raise ValueError("standardize must be a boolean")
    explain = statement.get("explain_weights", False)
    if type(explain) is not bool or (explain and not (statement.get("from_records") and standardized)):
        raise ValueError("Use explain_weights true with from_records and standardize")
    additions = {}
    if standardized:
        weights, values, sign, tests = standardize(rows)
        for test, label in zip(tests, [headers[1], headers[2], "Comparison"], strict=True):
            spans.append(dict(lean=test, meaning=f"Common weights · {label}"))

        def percent(v):
            n = round(v * 10000)
            return f"{n//100}.{n%100:02d}%"

        results.append(["Common weights", *[percent(v) for v in values], sign])
        additions["evidence"] = (
            "Give both columns the same mix. Multiply each row fraction by the combined number of observations in that row "
            f"({', '.join(map(str,weights))}, in table order), sum and divide by {sum(weights)}. "
            "The percentages are rounded to two decimal places. This comparison uses a chosen reference population."
        )
    order_check = None
    if "order_claim" in statement:
        from .orders import comparison

        additions["order_result"], order_check = comparison(
            statement["order_claim"],
            headers,
            rows,
            standardized=standardized,
            records=statement.get("from_records", False),
        )
        if not statement.get("from_records"):
            spans.append(order_check)
    name = f"compareStrata{index}"
    source = (
        f"theorem {name} :\n    " + " ∧\n    ".join(item["lean"] for item in spans) + " := by\n  decide\n"
    )
    if order_check:
        source = "set_option synthInstance.maxSize 1024\n" + source
    fields = dict(
        **additions,
        title=(statement["comparison_label"] + " · " if "comparison_label" in statement else "")
        + "Does pooling change the comparison?",
        kind="inference",
        text=(
            "Pooling reverses the strict ordering seen in every row."
            if reversal
            else "There is no strict reversal common to all rows."
        ),
        rests_on=[ref],
        table=dict(
            caption=f"Compare the fraction for {headers[1]} with that for {headers[2]}.",
            columns=[*headers, "Order"],
            rows=results,
        ),
        proof=(
            "Compare each pair by cross multiplication. For the pooled comparison, add the counts and totals separately. "
            "Each column weights a row by its share of that column’s total. Different weights can reverse an ordering."
        ),
        assumptions="Each numerator counts observations among the corresponding total. Pooling assumes the rows count disjoint observations.",
        scope="Lean checks the displayed cross-product comparisons on natural numbers. The generator checks that all denominators are positive."
        + (" Lean also checks both exact weighted fractions and their ordering." if standardized else ""),
        limit="The comparisons describe this table. Selection, measurement and representativeness require separate evidence.",
        alignment=spans,
        formal=dict(
            module=f"Strata{index}",
            name=name,
            dependency="Nat",
            sha256=hashlib.sha256(source.encode()).hexdigest(),
        ),
    )
    if order_check:
        result = fields["order_result"]
        fields["title"] = result["proposed"]
        fields["text"] = f'{result["verdict"]} by the counts. {result["detail"]}'
    if "from_records" in statement:
        from .record_rates import link_rates

        if statement["from_records"] is not True or "frequencies" not in statements[ref]:
            raise ValueError("Use from_records true with a frequency table")
        raw = datasets[statements[ref]["frequencies"]["file"]]
        return link_rates(fields, statements[ref], raw, index, standardized, explain, order_check)
    return fields, source
