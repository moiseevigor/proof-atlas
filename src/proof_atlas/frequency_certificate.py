"""Reconcile plain frequency records with literal Markdown fractions in Lean."""

import hashlib
import json
import re

from .frequencies import read_cells
from .strata import parse_table
from .transcription import DECIMAL_PARSER


def audit_prefix(statement, raw, name):
    spec = statement["frequencies"]
    headers, rows = parse_table(statement["excerpt"])
    cells = read_cells(headers, spec, raw)
    csv = raw.decode("utf-8-sig").splitlines()
    table = statement["excerpt"].splitlines()
    if not all(re.fullmatch(r"[a-zA-Z0-9 ._:,()/|+\t-]+", s) for s in csv + table):
        raise ValueError("Lean frequency audit requires plain unquoted ASCII records and table labels")
    names = csv[0].split(",")
    if len(csv) != 1 + len(cells) or any(len(line.split(",")) != len(names) for line in csv):
        raise ValueError("Expected one CSV record per line")
    dims = [headers[0], spec["group"], spec["outcome"], spec["frequency"]]
    dept, group, outcome, freq = [names.index(label) for label in dims]
    for count, i in cells.values():
        if csv[i].split(",")[freq] != str(count):
            raise ValueError("Use canonical decimal frequencies")
    if any(re.search(r"(?<![0-9])0[0-9]", line.split("|", 2)[-1]) for line in table[2:]):
        raise ValueError("Use canonical decimal fractions")
    yes, no = map(json.dumps, spec["levels"])
    prefix = f"""theorem {name} :
    let csv := {json.dumps(csv)}
    let table := {json.dumps(table)}
{DECIMAL_PARSER}    let fields := fun (i : Nat) => List.splitOn ',' (csv[i]?.getD "").toList
    let row := fun (i : Nat) => (List.splitOn '|' (table[i]?.getD "").toList).map trim
    let record := fun (i : Nat) (stratum group outcome : List Char) (count : Nat) =>
      let values := fields i
      values[{dept}]? == some stratum && values[{group}]? == some group && values[{outcome}]? == some outcome &&
      values[{freq}]?.bind decimal == some count
    let audit := fun (i j yes no accepted total : Nat) =>
      let stratum := (row i)[1]?.getD []
      let group := (row 0)[j]?.getD []
      let ratio := List.splitOn '/' ((row i)[j]?.getD [])
      (ratio.mapM decimal == some [accepted, total]) &&
      record yes stratum group {yes}.toList accepted &&
      record no stratum group {no}.toList (total - accepted) &&
      (accepted ≤ total && total > 0)
"""
    tests = [
        dict(
            lean=f"((fields 0)[{names.index(h)}]? = some {json.dumps(h)}.toList)", meaning=f"CSV column · {h}"
        )
        for h in dims
    ]
    tests.append(dict(lean=f"((row 0)[1]? = some {json.dumps(headers[0])}.toList)", meaning="Stratum header"))
    return prefix, tests, cells, freq


def derive(statement, statements, index, *, raw):
    name = f"frequencyAudit{index}"
    spec = statement["frequencies"]
    headers, rows = parse_table(statement["excerpt"])
    prefix, tests, cells, _ = audit_prefix(statement, raw, name)
    for i, (label, counts) in enumerate(rows, 2):
        for j, group_name in enumerate(headers[1:]):
            indices = [cells[label, group_name, level][1] for level in spec["levels"]]
            a, b = counts[2 * j : 2 * j + 2]
            tests.append(
                dict(
                    lean=f"(audit {i} {j+2} {indices[0]} {indices[1]} {a} {b} = true)",
                    meaning=f"{label} · {group_name} · records {indices[0]} and {indices[1]}",
                    cell=[2 * (i - 2) + j + 1, 1],
                )
            )
    source = prefix + "    " + " ∧\n    ".join(t["lean"] for t in tests) + " := by\n  decide\n"
    return (
        dict(
            proof="Read the stratum and group from the manuscript. Match both CSV records to those labels and their outcome categories. Check the first frequency against the numerator and the other against the remainder of the positive total.",
            scope="Lean parses the selected CSV and manuscript strings and checks each displayed fraction. Python checks the file digests, record coverage and uniqueness of the keys.",
            alignment=tests,
            formal=dict(
                name=name,
                module=f"FrequencyAudit{index}",
                dependency="Nat",
                sha256=hashlib.sha256(source.encode()).hexdigest(),
            ),
        ),
        source,
    )


def input_routes(statement, packet, raw):
    from .transcription import row_routes

    return [
        (
            "CSV",
            row_routes(packet, dict(raw_lines=raw.decode("utf-8-sig").splitlines(), first_line=0), "csv"),
        ),
        (
            "Manuscript",
            row_routes(
                packet, dict(raw_lines=statement["excerpt"].splitlines(), first_line=statement["at"]), "table"
            ),
        ),
    ]


def source_table(statement, statements, place):
    if statement.get("reversal", {}).get("from_records"):
        statement = statements[place[statement["reversal"]["comparison"]]]
    if statement.get("from_records"):
        return statements[place[statement["strata"]]]
    if statement.get("frequency_audit"):
        return statement
    return None
