"""Compare two validated registers by stable report ID, preserving both evidence paths."""

import gzip
from html import escape
from itertools import combinations
import json
from pathlib import Path
import tempfile
from urllib.parse import urlencode

from .project import build, validate
from .tracing import source_routes
from .units import parse_units


def snapshot(directory, claim):
    root = Path(directory)
    validate(root, packets=True)
    plan = json.loads((root / "annotations.json").read_bytes())
    statements = plan["statements"]
    choices = [
        (i, s) for i, s in enumerate(statements) if "units" in s and (claim is None or s["id"] == claim)
    ]
    if len(choices) != 1:
        raise ValueError("Select one units conclusion with --claim")
    pos, conclusion = choices[0]
    register = next(s for s in statements if s["id"] == conclusion["units"])
    headers, rows = parse_units(register["excerpt"])
    book = json.loads((root / "books.json").read_bytes())[0]
    (index,) = book["claims"][pos]["ids"]
    packet = json.loads(gzip.decompress((root / f"terms/{index}.gz").read_bytes()))
    paths = source_routes(packet)

    def route(span):
        matches = [p for p in paths[span] if p.startswith("type/")]
        if len(matches) != 1:
            raise ValueError("Expected one statement position")
        return matches[0]

    records = {
        r[0]: dict(values=r[1:], line=register["at"] + i + 2, route=route(str(tuple(r))))
        for i, r in enumerate(rows)
    }
    profiles = conclusion["pair_profiles"] if conclusion.get("pair_index") else []
    pairs = {(p["left"], p["right"]): route(p["lean"]) for p in profiles}
    cells = {tuple(a["cell"]): route(a["lean"]) for a in conclusion["alignment"] if "cell" in a}
    info = dict(
        file=plan["file"],
        manuscript_sha256=plan["sha256"],
        claim=conclusion["id"],
        register=register["id"],
        position=pos,
        index=index,
        theorem=packet["name"],
        packet_sha256=json.loads((root / "atlas.json").read_bytes())[index]["sha"],
        pair_index=conclusion.get("pair_index", False),
    )
    from .manuscript import Manuscript, book_source

    _, header = book_source(plan["file"])
    manuscript = Manuscript(((root / "original" if header else root) / plan["file"]).read_bytes())
    lines = manuscript.text.split("\n")
    return dict(
        raw_lines=lines[register["at"] + 1 : register["end"]],
        first_line=register["at"] + 2,
        info=info,
        headers=headers,
        records=records,
        pairs=pairs,
        cells=cells,
        counts=conclusion["table"]["rows"],
    )


def differences(before, after):
    headers = before["headers"]
    if headers != after["headers"] or any(
        before["info"][k] != after["info"][k] for k in ("claim", "register")
    ):
        raise ValueError("Expected the same register, conclusion and ordered columns")
    old, new = before["records"], after["records"]
    common = old.keys() & new.keys()
    changes, moved, changed = [], [], set()
    for key in sorted(old.keys() | new.keys()):
        a, b = old.get(key), new.get(key)
        if key in common:
            if a["line"] != b["line"]:
                moved.append(dict(report=key, before=a["line"], after=b["line"]))
            columns = [h for h, x, y in zip(headers[1:], a["values"], b["values"], strict=True) if x != y]
            if not columns:
                continue
            changed.add(key)
            status = "changed"
        else:
            columns = []
            status = "added" if a is None else "removed"
        changes.append(dict(report=key, status=status, columns=columns, before=a, after=b))
    pairs = []
    for left, right in combinations(sorted(common) if changed else [], 2):
        if left not in changed and right not in changed:
            continue

        def matches(records):
            return [
                h
                for h, x, y in zip(
                    headers[1:], records[left]["values"], records[right]["values"], strict=True
                )
                if x == y
            ]

        a, b = matches(old), matches(new)
        if a != b:
            pairs.append(
                dict(
                    left=left,
                    right=right,
                    before=dict(shared=a, route=before["pairs"].get((left, right))),
                    after=dict(shared=b, route=after["pairs"].get((left, right))),
                )
            )
    counts = []
    for i, header in enumerate(headers, 1):
        for j, metric in enumerate(("distinct", "pairs"), 1):

            def cell(side):
                return dict(value=side["counts"][i - 1][j], route=side["cells"][i, j])

            counts.append(dict(column=header, metric=metric, before=cell(before), after=cell(after)))
    return dict(
        before=before["info"],
        after=after["info"],
        headers=headers,
        records=changes,
        moved=moved,
        pairs=pairs,
        common_reports=len(common),
        counts=counts,
        counts_equal=all(c["before"]["value"] == c["after"]["value"] for c in counts),
        scope="Only pairs of report IDs present in both editions are compared. Stable report IDs and column meanings are assumed. No new Lean compilation.",
    )


def page(report):
    def link(side, item, text):
        if not item["route"]:
            return escape(text) + " (computed)"
        data = report[side]
        query = urlencode(
            dict(
                book=0,
                claim=data["position"],
                id=data["index"],
                mode="lean",
                view="tree",
                route=item["route"],
            ),
            safe="/",
        )
        return f'<a href="{side}/#{escape(query)}">{escape(text)}</a>'

    def table(title, rows):
        if not rows:
            return ""
        body = "".join(
            f'<tr><th scope="row">{escape(label)}</th><td>{a}</td><td>{b}</td></tr>' for label, a, b in rows
        )
        return f'<table class="study_matrix"><caption>{title}</caption><thead><tr><th>Item</th><th>Original</th><th>Revision</th></tr></thead><tbody>{body}</tbody></table>'

    sides = ("before", "after")
    pairs, records, counts = [], [], []
    for pair in report["pairs"]:
        pairs.append(
            (
                f'{pair["left"]}–{pair["right"]}',
                *[link(s, pair[s], ", ".join(pair[s]["shared"]) or "None") for s in sides],
            )
        )
    for row in report["records"]:
        values = []
        for s in sides:
            item = row[s]
            if item is None:
                values.append("Absent")
                continue
            text = ", ".join(
                f"{h} {v}"
                for h, v in zip(report["headers"][1:], item["values"], strict=True)
                if not row["columns"] or h in row["columns"]
            )
            values.append(link(s, item, text) + f'<br>Line {item["line"]}')
        records.append((str(row["report"]), *values))
    for c in report["counts"]:
        counts.append(
            (c["column"] + " · " + c["metric"], *[link(s, c[s], str(c[s]["value"])) for s in sides])
        )
    css = "".join(
        (Path(__file__).with_name("study") / name).read_text()
        for name in ("study.css", "table.css", "comparison.css")
    )
    headline = "All register counts agree" if report["counts_equal"] else "Register counts differ"
    if report["counts_equal"] and pairs:
        headline = "Same counts, different report pairs"
    note = (
        ""
        if all(report[side]["pair_index"] for side in sides)
        else " Values marked computed have no pair link."
    )
    proof = ""
    if "comparison" in report:
        certificate = report["comparison"]
        checks = "".join(link("comparison", item, item["label"]) for item in certificate["checks"])
        axioms = ", ".join(certificate["axioms"]) or "none"
        proof = f'<section><h2>Check the comparison in Lean</h2><p>Compiled with Lean {escape(certificate["lean"])}. Reported axioms — {escape(axioms)}.</p><nav>{checks}</nav></section>'
        if "transcription" in certificate:
            proof += "<h2>Manuscript rows read by Lean</h2><p>Open a line to inspect its exact string in the compiled statement. The two transcription checks compare the decoded rows with the registers sorted by report ID.</p>"
            for side, label in (("before", "Original"), ("after", "Revision")):
                proof += f'<details><summary>{label} · {escape(report[side]["file"])}</summary>'
                for row in certificate["transcription"][side]:
                    proof += f'<p>{link("comparison",row,"Line "+str(row["line"]))} <code>{escape(row["text"])}</code></p>'
                proof += "</details>"
    return f"""<!doctype html><html lang="en" class="study_reader"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Report comparison · Proof Atlas</title><style>{css}
</style><body><header>Proof Atlas <span>Register comparison</span></header>
<article class="study_comparison"><small>{report['common_reports']} reports in common</small><h1>{headline}</h1>
<p>{len(records)} added, removed or revised records. {len(pairs)} pairs have a different set of matching columns.</p>
<p>Select a value to inspect the corresponding archived Lean expression. Use browser Back to return.{note}</p>
{table("Shared identifiers for changed pairs",pairs)}
{proof}
{table("Report IDs and revised fields",records)}
{table("Distinct IDs and pairs sharing an ID",counts)}
<p>{escape(report["scope"])} A change in the register does not establish which edition is accurate.</p>
<footer><a href="before/">Original article</a> <a href="after/">Revised article</a> <a href="comparison.json">Full comparison including line moves</a></footer>
</article></body></html>"""


def compare_units(
    original, candidate, claim=None, site=None, *, compile_sources=False, lean="lean", transcribe=False
):
    compile_sources = compile_sources or transcribe
    if compile_sources and site is None:
        raise ValueError("Use --site to retain the compiled comparison")
    if site is None:
        return differences(snapshot(original, claim), snapshot(candidate, claim))
    output = Path(site).resolve()
    for source in (original, candidate):
        if output.is_relative_to(Path(source).resolve()):
            raise ValueError("Keep the comparison site outside both editions")
    if output.exists():
        raise ValueError("Choose a new comparison site directory")
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        staged = Path(tmp) / "site"
        build(original, staged / "before")
        build(candidate, staged / "after")
        before, after = snapshot(staged / "before", claim), snapshot(staged / "after", claim)
        report = differences(before, after)
        if compile_sources:
            from .unit_certificate import comparison_data

            comparison_data(before, after, report, tmp, lean, transcribe=transcribe)
        (staged / "index.html").write_text(page(report), encoding="utf-8")
        (staged / "comparison.json").write_text(
            json.dumps(report, indent=2, ensure_ascii=False), encoding="utf-8"
        )
        staged.rename(output)
    return report
