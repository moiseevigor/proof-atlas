"""Generate a closed Lean comparison from two validated finite registers."""

import re
import hashlib
import json
import tempfile
from pathlib import Path

from . import starter
from .lean import compile_generated
from .project import build, validate
from .replay import source_jobs, canonical
from .tracing import source_routes


from .transcription import DECIMAL_PARSER, row_routes

ROW_PARSER = (
    DECIMAL_PARSER
    + """    let parse := fun (line : String) =>
      let cells := List.splitOn '|' (trim line.toList)
      if cells.head? == some [] && cells.getLast? == some []
      then (cells.dropLast.drop 1).mapM decimal else none
    let decode := fun (ls : List String) => (ls.mapM parse).map
      (fun rows => rows.foldr (fun r acc =>
        let less := fun (x : List Nat) => x.headD 0 < r.headD 0
        acc.takeWhile less ++ (r :: acc.dropWhile less)) [])
"""
)


def literals(side):
    lines = side["raw_lines"]
    if len(lines) != len(side["records"]) or not all(re.fullmatch(r"[0-9| \t]+", line) for line in lines):
        raise ValueError("Transcription needs complete numeric rows using pipes, spaces or tabs")
    return json.dumps(lines)


def theorem(before, after, report, *, transcribe=False):
    # Only canonical natural numbers and booleans enter Lean. Labels stay in the reader.
    def rows(side):
        return [(key, row["values"]) for key, row in sorted(side["records"].items())]

    def changed(status):
        entries = [r for r in report["records"] if r["status"] == status]
        if status == "changed":
            return [(r["report"], r["before"]["values"], r["after"]["values"]) for r in entries]
        side = "before" if status == "removed" else "after"
        return [(r["report"], r[side]["values"]) for r in entries]

    def stats(side):
        values = [c[side]["value"] for c in report["counts"]]
        return list(zip(values[::2], values[1::2], strict=True))

    def flags(pair, side):
        return [h in pair[side]["shared"] for h in before["headers"][1:]]

    width = len(before["headers"])
    pairs = [(p["left"], p["right"], flags(p, "before"), flags(p, "after")) for p in report["pairs"]]
    prefix = f"""theorem registerRevision :
    let original : List (Nat × List Nat) := {rows(before)}
    let revised : List (Nat × List Nat) := {rows(after)}
    let common := original.flatMap (fun a =>
      (revised.filter (fun b => a.1 == b.1)).map (fun b => (a.1, a.2, b.2)))
    let agree := fun (x y : List Nat) => List.zipWith (fun a b => a == b) x y
    let pairs := common.flatMap (fun a =>
      (common.filter (fun b => a.1 < b.1)).map (fun b =>
        (a.1, b.1, agree a.2.1 b.2.1, agree a.2.2 b.2.2)))
    let stats := fun (rows : List (Nat × List Nat)) =>
      (List.range {width}).map (fun j =>
        let ids := rows.map (fun r => (r.1 :: r.2)[j]?)
        (ids.eraseDups.length, (ids.eraseDups.map (fun k => let n := ids.count k; n * (n - 1) / 2)).sum))
"""
    checks = [
        ("Reports in both registers", f'common.length = {report["common_reports"]}'),
        (
            "Removed reports",
            f'original.filter (fun r => !(revised.any (fun s => r.1 == s.1))) = {changed("removed")}',
        ),
        (
            "Added reports",
            f'revised.filter (fun r => !(original.any (fun s => r.1 == s.1))) = {changed("added")}',
        ),
        ("Reassigned reports", f'common.filter (fun r => r.2.1 != r.2.2) = {changed("changed")}'),
        ("Changed pairs", f"pairs.filter (fun p => p.2.2.1 != p.2.2.2) = {str(pairs).lower()}"),
        ("Original counts", f'stats original = {stats("before")}'),
        ("Revised counts", f'stats revised = {stats("after")}'),
        (
            "Do all counts agree?",
            f'(stats original == stats revised) = {str(report["counts_equal"]).lower()}',
        ),
    ]
    if transcribe:
        prefix += (
            f"    let oldLines := {literals(before)}\n    let newLines := {literals(after)}\n" + ROW_PARSER
        )
        checks = [
            ("Original transcription", "decode oldLines = some (original.map (fun r => r.1 :: r.2))"),
            ("Revised transcription", "decode newLines = some (revised.map (fun r => r.1 :: r.2))"),
            *checks,
        ]
    source = prefix + "    " + " ∧\n    ".join(f"({span})" for _, span in checks) + " := by\n  decide\n"
    return source, checks


def comparison_data(before, after, report, work, lean, archived=None, *, transcribe=False):
    source, checks = theorem(before, after, report, transcribe=transcribe)
    digest = hashlib.sha256(source.encode()).hexdigest()
    statement = dict(
        id="comparison",
        number="3",
        kind="inference",
        title="Which relationships changed?",
        text=f'{report["common_reports"]} common report IDs. {len(report["pairs"])} pairs changed their matching columns. '
        + ("All aggregate counts agree." if report["counts_equal"] else "Some aggregate counts differ."),
        rests_on=["original", "revised"],
        proof="Join equal report IDs. Compare every pair in the join once, smaller ID first. Retain the pair exactly when the two lists of agreement flags differ. For each column separately, sum n × (n − 1) / 2 over its groups of size n.",
        assumptions="Report IDs refer to the same units across versions. The columns have the same meanings in both registers.",
        evidence="Read each pair as two report IDs followed by the original flags and then the revised flags. True means equal values within the pair. Flag order follows "
        + ", ".join(report["headers"][1:])
        + ". Count tuples give distinct IDs and matching pairs, starting with the report ID column.",
        scope="Lean checks the listed additions, removals, changed rows, changed pairs and aggregate counts on the two literal registers sorted by report ID.",
        limit="The extraction of IDs, column labels, source lines and the identity of units across editions require separate review.",
        alignment=[dict(lean=span, meaning=label) for label, span in checks],
        formal=dict(name="registerRevision", module="RegisterRevision", dependency="Nat", sha256=digest),
    )
    if transcribe:
        statement["proof"] = (
            "Split each manuscript row at the pipes. Read the digits as natural numbers and sort by report ID. Compare every decoded cell with the numeric input before comparing the two editions. "
            + statement["proof"]
        )
        statement["scope"] += " Lean also checks both transcriptions from the selected numeric row strings."
        statement["limit"] = (
            "The choice of table, headers, source locations and meaning of each identifier still require review."
        )
    if archived is None:
        record = compile_generated(statement, source, lean)
    else:
        terms = json.loads((archived / "atlas.json").read_bytes())
        jobs, axioms = source_jobs(archived, terms)
        ((_, term, raw, packet),) = jobs
        if raw != source.encode() or packet["trace"]["spans"] != [span for _, span in checks]:
            raise ValueError("Archived comparison differs from the two input registers")
        record = dict(
            version="4.33.1",
            module="RegisterRevision",
            dep="Nat",
            source=source + "\n#print axioms registerRevision\n",
            packet=packet,
            axioms=axioms["registerRevision"],
            olean_sha=term["hash"],
            line=1,
            path=term["path"],
        )
    routes = source_routes(record["packet"])
    positions = []
    for label, span in checks:
        paths = [p for p in routes[span] if p.startswith("type/")]
        if len(paths) != 1:
            raise ValueError("Expected one compiled position per comparison")
        positions.append(dict(label=label, route=paths[0], span=span))
    statements = []
    for i, (name, side) in enumerate([("original", before), ("revised", after)], 1):
        info = side["info"]
        statements.append(
            dict(
                id=name,
                number=str(i),
                kind="observation",
                title=name.capitalize() + " register",
                text="Input rows in increasing report ID order.",
                table=dict(
                    caption=info["file"],
                    columns=report["headers"],
                    rows=[[key, *row["values"]] for key, row in sorted(side["records"].items())],
                ),
                evidence=f'Manuscript SHA-256 {info["manuscript_sha256"]}. Register packet SHA-256 {info["packet_sha256"]}.',
            )
        )
    paper = dict(
        name="Comparison of two registers",
        key="revision-" + digest[:12],
        file="comparison.tex",
        question="Can the same totals hide a different assignment?",
        lead="Inspect the two inputs and the complete comparison.",
        groups=[[0, "Register comparison", "Read the inputs before interpreting the difference."]],
        statements=[*statements, statement],
    )
    data = Path(work) / "data"
    starter.build(paper, data, formal={"comparison": record})
    if archived is None:
        build(data, Path(work) / "site/comparison")
    else:
        # Both packets were checked against the uncompressed digest in atlas.json.
        # Compression bytes vary across Python and zlib versions.
        def manifest(directory):
            return [r for r in validate(directory, packets=True) if r["path"] != "terms/0.gz"]

        if manifest(data) != manifest(archived):
            raise ValueError("Archived comparison data differ from regenerated pages")
    report["comparison"] = dict(
        position=2,
        index=0,
        theorem="registerRevision",
        source_sha256=digest,
        axioms=record["axioms"],
        lean=record["version"],
        checks=positions,
    )
    report["scope"] = (
        report["scope"].removesuffix(" No new Lean compilation.")
        + " Lean checks the comparison of the two literal registers. The mapping from manuscript to register remains a separate check."
    )

    if transcribe:
        report["comparison"]["transcription"] = dict(
            before=row_routes(record["packet"], before, "oldLines"),
            after=row_routes(record["packet"], after, "newLines"),
        )
        report["scope"] = report["scope"].replace(
            "The mapping from manuscript to register remains a separate check.",
            "Lean decodes the numeric row strings. Python checks their locations against the manuscript. Header interpretation remains editorial.",
        )


def check_comparison(site):
    """Check all three data editions and the comparison page without executing Lean."""
    from .unit_review import differences, page, snapshot

    root = Path(site)
    saved = json.loads((root / "comparison.json").read_bytes())
    claim = saved["before"]["claim"]
    before, after = snapshot(root / "before", claim), snapshot(root / "after", claim)
    report = differences(before, after)
    with tempfile.TemporaryDirectory() as work:
        comparison_data(
            before,
            after,
            report,
            work,
            None,
            root / "comparison",
            transcribe="transcription" in saved["comparison"],
        )
    if canonical(report) != canonical(saved) or page(report).encode() != (root / "index.html").read_bytes():
        raise ValueError("Comparison report or links differ from the three editions")
    return report
