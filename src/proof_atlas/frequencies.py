"""Reconcile an excerpt of count/total cells with a pinned, long-format CSV."""

import csv
import hashlib
import io
import re
from urllib.parse import urlsplit

from .strata import parse_table


def reconcile(excerpt, spec, raw):
    if hashlib.sha256(raw).hexdigest() != spec["sha256"]:
        raise ValueError("Changed frequency CSV")
    for field in ("url", "documentation"):
        url = urlsplit(spec[field])
        if url.scheme != "https" or not url.hostname:
            raise ValueError("Use HTTPS dataset links")
    headers, rows = parse_table(excerpt)
    cells = read_cells(headers, spec, raw)
    outcomes = spec["levels"]
    audit = []
    for label, counts in rows:
        for i, group in enumerate(headers[1:]):
            pair = [cells.pop((label, group, level), None) for level in outcomes]
            if None in pair:
                raise ValueError(f"Missing frequency for {label}, {group}")
            (yes, j), (no, k) = pair
            if counts[2 * i : 2 * i + 2] != [yes, yes + no]:
                raise ValueError(f"Table disagrees with CSV for {label}, {group}")
            audit.append([f"{label} · {group}", f"{yes} + {no} = {yes+no}", f"{j}, {k}"])
    if cells:
        raise ValueError("Unaccounted frequency cells")
    return dict(
        caption=f"{outcomes[0]} plus {outcomes[1]}. Records start at 1 after the header.",
        columns=[headers[0] + " · " + spec["group"], "Total", "CSV records"],
        rows=audit,
    )


def frequencies(paper, folder, *, checking=False):
    files = {}
    for statement in paper["statements"]:
        if "frequencies" not in statement:
            continue
        spec = statement["frequencies"]
        name = spec["file"]
        if not re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.-]*\.csv", name):
            raise ValueError("Expected a simple CSV filename")
        path = folder / name
        if path.is_symlink() or not path.is_file():
            raise ValueError("Missing or linked frequency CSV")
        if name not in files:
            files[name] = path.read_bytes()
        audit = reconcile(statement["excerpt"], spec, files[name])
        if checking:
            if statement.get("table") != audit:
                raise ValueError("Changed frequency audit")
        elif "table" in statement:
            raise ValueError("Leave the frequency audit table to the generator")
        else:
            statement["table"] = audit
    return files


def read_cells(headers, spec, raw):
    columns = [headers[0], spec["group"], spec["outcome"], spec["frequency"]]
    outcomes = spec["levels"]
    if (
        len(set(columns)) != 4
        or not isinstance(outcomes, list)
        or len(outcomes) != 2
        or len(set(outcomes)) != 2
    ):
        raise ValueError("Expected distinct dimensions and two outcome levels")
    stream = csv.reader(io.StringIO(raw.decode("utf-8-sig"), newline=""), strict=True)
    cells = {}
    try:
        names = next(stream, [])
        if len(set(names)) != len(names) or not set(columns) <= set(names):
            raise ValueError("Missing or repeated frequency columns")
        indices = [names.index(c) for c in columns]
        for record, row in enumerate(stream, 1):
            if len(row) != len(names):
                raise ValueError("Malformed CSV record")
            label, group, outcome, value = [row[i] for i in indices]
            key = (label, group, outcome)
            if key in cells or not re.fullmatch("[0-9]+", value):
                raise ValueError("Duplicate cell or invalid frequency")
            cells[key] = (int(value), record)
    except csv.Error as error:
        raise ValueError("Invalid frequency CSV") from error
    return cells
