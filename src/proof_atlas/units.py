"""Count distinct identifiers and row pairs sharing an identifier in a manuscript table."""

from collections import Counter
import hashlib
import re


def parse_units(excerpt):
    lines = []
    for line in excerpt.splitlines():
        cells = [part.strip() for part in line.split("|")]
        if cells[0] or cells[-1] or len(cells) < 4 or not all(cells[1:-1]):
            raise ValueError("Supply at least two pipe-delimited identifier columns")
        lines.append(cells[1:-1])
    if len(lines) < 3 or any(len(row) != len(lines[0]) for row in lines):
        raise ValueError("Supply a rectangular identifier table with a header and separator")
    headers, separator, *body = lines
    if len(set(headers)) != len(headers) or not all(re.fullmatch(r":?-{3,}:?", c) for c in separator):
        raise ValueError("Use distinct column names and a Markdown separator")
    if not all(re.fullmatch(r"0|[1-9][0-9]*", c) for row in body for c in row):
        raise ValueError("Use nonnegative integer identifiers with no leading zeros or missing values")
    rows = [list(map(int, row)) for row in body]
    if len({r[0] for r in rows}) != len(rows):
        raise ValueError("The first column must uniquely identify each report")
    return headers, rows


def pair_profiles(headers, rows):
    """Enumerate in source order, orienting each pair by its unique report ID."""
    projections = [".2" * j + (".1" if j < len(headers) - 1 else "") for j in range(1, len(headers))]
    comparisons = ", ".join(f"a{path} == b{path}" for path in projections)
    expression = (
        "(rows.flatMap (fun a => (rows.filter (fun b => a.1 < b.1)).map "
        f"(fun b => (a.1, b.1, [{comparisons}]))))"
    )
    pairs = []
    for a in rows:
        for b in rows:
            if a[0] >= b[0]:
                continue
            flags = [x == y for x, y in zip(a[1:], b[1:], strict=True)]
            literal = f"({a[0]}, {b[0]}, {str(flags).lower()})"
            pairs.append(dict(left=a[0], right=b[0], matches=flags, lean=literal))
    return expression, pairs


def derive(statement, statements, index):
    ref = statement["units"]
    if not isinstance(ref, str) or ref == statement["id"] or ref not in statements:
        raise ValueError("Name a separate statement containing the identifier table")
    headers, rows = parse_units(statements[ref]["excerpt"])
    if "table" in statements[ref]:
        table = statements[ref]["table"]
        if table["columns"] != headers or [[str(v) for v in row] for row in table["rows"]] != [
            [str(v) for v in row] for row in rows
        ]:
            raise ValueError("Displayed identifiers differ from the manuscript register")
    types = " × ".join(["Nat"] * len(headers))
    literals = ", ".join(str(tuple(row)) for row in rows)
    results, spans, groups = [], [], []
    for j, header in enumerate(headers):
        counts = Counter(row[j] for row in rows)
        pairs = sum(n * (n - 1) // 2 for n in counts.values())
        results.append([header, len(counts), pairs])
        path = ".2" * j + (".1" if j < len(headers) - 1 else "")
        distinct = f"(rows.map (fun r => r{path})).eraseDups.length = {len(counts)}"
        matches = f"(rows.flatMap (fun a => rows.filter (fun b => a.1 < b.1 && a{path} == b{path}))).length = {pairs}"
        spans.append(dict(lean=distinct, meaning=f"Distinct identifiers · {header}", cell=[j + 1, 1]))
        spans.append(dict(lean=matches, meaning=f"Pairs of reports sharing {header}", cell=[j + 1, 2]))
        repeated = [f"{k} ({n} reports)" for k, n in counts.items() if n > 1]
        if repeated:
            groups.append(f"{header} · " + ", ".join(repeated))
    for row in rows:
        spans.append(dict(lean=str(tuple(row)), meaning=f"Source row · {headers[0]} {row[0]}"))
    checks = [item["lean"] for item in spans if "cell" in item]
    additions = {}
    if type(statement.get("pair_index", False)) is not bool:
        raise ValueError("pair_index must be a boolean")
    if statement.get("pair_index"):
        expression, pairs = pair_profiles(headers, rows)
        checks.append(expression + " = [" + ", ".join(pair["lean"] for pair in pairs) + "]")
        spans.append(
            dict(lean=expression, meaning="Enumerate all pairs and compare " + ", ".join(headers[1:]))
        )
        for pair in pairs:
            spans.append(
                dict(
                    lean=pair["lean"],
                    meaning=f"Reports {pair['left']} and {pair['right']} · matching columns in register order",
                )
            )
        additions["pair_profiles"] = pairs
    name = f"countUnits{index}"
    source = (
        f"theorem {name} :\n    let rows : List ({types}) := [{literals}]\n    "
        + " ∧\n    ".join(f"({check})" for check in checks)
        + " := by\n  decide\n"
    )
    return (
        dict(
            **additions,
            title="How many units do the reports represent?",
            kind="inference",
            text=f"Read each column separately. The {len(rows)} reports give "
            + ", ".join(f"{n} distinct {label} IDs" for label, n, _ in results[1:])
            + ".",
            rests_on=[ref],
            table=dict(
                caption="Each pair consists of two different reports. A pair can match in several columns.",
                columns=["Identifier", "Distinct IDs", "Pairs sharing ID"],
                rows=results,
            ),
            evidence=(
                "Repeated IDs by column. " + ". ".join(groups) + "."
                if groups
                else "No column contains a repeated ID."
            ),
            proof="A group of n reports contributes n × (n − 1) / 2 pairs. Add these counts within a column. "
            "Lean enumerates matching pairs in increasing report ID order, so each pair occurs once.",
            assumptions="Each row is one report. Within each column, equal IDs must refer to the same unit and different IDs to different units.",
            scope="Lean checks distinct identifier counts and matching pair counts in the literal table. The first count also checks report ID uniqueness against the recorded row count."
            + (
                " It also checks the complete list of report pairs and which columns agree for each pair."
                if additions
                else ""
            ),
            limit="IDs can be assigned incorrectly. Neither distinct IDs nor repeated IDs determine statistical independence.",
            alignment=spans,
            formal=dict(
                module=f"Units{index}",
                name=name,
                dependency="Nat",
                sha256=hashlib.sha256(source.encode()).hexdigest(),
            ),
        ),
        source,
    )
