"""Generate a small, single-manuscript edition from a structured outline."""

import gzip
import hashlib
import html
import json
import re
from urllib.parse import urlsplit
from pathlib import Path
from .project import validate
from .frequency_certificate import input_routes, source_table
from .inputs import mapped_inputs
from .tracing import source_routes


def source_link(source, statement):
    url = urlsplit(source["url"])
    if url.scheme != "https" or not url.hostname or url.fragment:
        raise ValueError("Expected an HTTPS source URL without a fragment")
    if not re.fullmatch("[0-9a-f]{64}", source["sha256"]):
        raise ValueError("Expected a PDF SHA-256")
    page = statement["page"]
    if type(page) is not int or page < 1:
        raise ValueError("Expected a positive PDF page")
    return (
        f'<p><a href="{html.escape(source["url"])}#page={page}" target="_blank" rel="noopener noreferrer">'
        f'{html.escape(statement["locator"])} ↗</a></p>'
        f'<details><summary>Source edition</summary><p>{html.escape(source["title"])}</p>'
        f'<p>{html.escape(source["edition"])}</p><p>Recorded PDF SHA-256</p>'
        f'<code>{source["sha256"][:32]}<wbr>{source["sha256"][32:]}</code>'
        "<p>The external link opens the current file. Verify its digest before comparing editions.</p></details>"
    )


def table_routes(statement, routes):
    """Match one-based data cells to unique statement occurrences."""
    result = {}
    for entry in statement.get("alignment", []):
        if "cell" not in entry:
            continue
        row, col = entry["cell"]
        table = statement.get("table")
        if (
            not table
            or type(row) is not int
            or type(col) is not int
            or not 1 <= row <= len(table["rows"])
            or not 1 <= col < len(table["columns"])
            or (row, col) in result
        ):
            raise ValueError("Expected a distinct data cell within the table")
        paths = [path for path in (routes or {}).get(entry["lean"], {}) if path.split("/")[0] == "type"]
        if len(paths) != 1:
            raise ValueError("A table link requires one traced statement position")
        result[row, col] = paths[0]
    return result


def route_url(claim, index, path):
    return f"#book=0&amp;claim={claim}&amp;id={index}&amp;mode=lean&amp;view=tree&amp;route={path}"


def render_table(table, links=None, claim=None, index=None):
    columns = table["columns"]
    if not columns or not table["rows"]:
        raise ValueError("An evidence table requires columns and rows")
    cells = "".join(f'<th scope="col">{html.escape(label)}</th>' for label in columns)
    parts = [
        f'<table><caption>{html.escape(table["caption"])}</caption><thead><tr>{cells}</tr></thead><tbody>'
    ]
    for i, row in enumerate(table["rows"], 1):
        if len(row) != len(columns):
            raise ValueError("Evidence row does not match columns")
        parts.append(f'<tr><th scope="row">{html.escape(str(row[0]))}</th>')
        for j, value in enumerate(row[1:], 1):
            text = html.escape(str(value))
            if links and (i, j) in links:
                path = links[i, j]
                label = html.escape(f"{row[0]}, {columns[j]}, {value}. Inspect Lean statement")
                text = f'<a href="{route_url(claim,index,path)}" aria-label="{label}" data-cell-route="{path}">{text}</a>'
            parts.append(f"<td>{text}</td>")
        parts.append("</tr>")
    return "".join(parts) + "</tbody></table>"


def render_weights(statement, claim, index, routes):
    table = statement["table"]
    steps = [item for item in statement["alignment"] if "weight_step" in item]
    if len(steps) != 2 * (len(table["rows"]) - 2):
        raise ValueError("Expected two weight checks per stratum")
    parts = [
        "<h3>What changes when the mix changes?</h3>"
        "<p>Keep each row’s rate fixed. First use the row’s share of its own column, then its share of both columns combined. "
        "Multiply the rate by each share to see how many percentage points the row contributes to each result.</p>"
        "<p>Add the unrounded contributions down a column to recover the pooled and common-weight rates. "
        "The figures below are rounded separately to two decimal places.</p>"
    ]

    def number(n):
        return f"{n//100}.{n%100:02d}"

    for k, item in enumerate(steps):
        i, g, own, common, before, after = item["weight_step"]
        paths = [p for p in routes.get(item["lean"], {}) if p.split("/")[0] == "type"]
        if (i, g) != divmod(k, 2) or len(paths) != 1:
            raise ValueError("Expected an ordered weight check at one statement position")
        path = paths[0]
        row = table["rows"][i]
        label = html.escape(row[0])
        group = html.escape(table["columns"][g + 1])
        rate = html.escape(row[g + 1])
        if g == 0:
            parts.append(
                f'<details><summary>{html.escape(table["columns"][0])} {label} · common share {number(common)}%</summary>'
            )
        parts.append(
            f"<p><strong>{group}</strong> · rate {rate}<br>"
            f"Observed share {number(own)}% → {number(before)} percentage points<br>"
            f"Common share {number(common)}% → {number(after)} percentage points<br>"
            f'<a data-weight-route="{path}" href="{route_url(claim,index,path)}">Check {label} · {group} in Lean</a></p>'
        )
        if g == 1:
            parts.append("</details>")
    parts.append(
        "<p>In <code>step</code>, row and group start at zero. The next four numbers give both shares, then both contributions, in hundredths of a percentage point.</p>"
    )
    return "".join(parts)


def route_links(claim, index, routes):
    links = []
    counts = {"type": 0, "value": 0}
    for path in routes:
        root = path.split("/")[0]
        counts[root] += 1
        label = "Statement" if root == "type" else "Proof"
        url = route_url(claim, index, path)
        links.append(f'<a href="{url}" data-trace="{path}">{label} {counts[root]} ↗</a>')
    if len(links) < 3:
        return " · ".join(links)
    return (
        links[0]
        + f"<details><summary>{len(links)-1} more positions</summary>"
        + " · ".join(links[1:])
        + "</details>"
    )


def render_input(row, claim, index, paper, place):
    links = []
    for ref in row["premises"]:
        target = place[ref]
        s = paper["statements"][target]
        label = f"{html.escape(s['title'])} · L{s['at']}–{s['end']}"
        links.append(f'<a href="#book=0&amp;claim={target}" data-pick="0,{target}">{label}</a>')
    count = row["references"]
    if count is None:
        evidence = "Proof binder unmatched. Reference count unknown."
    elif count == 0:
        evidence = "No explicit reference. The theorem still assumes this input."
    else:
        path = row["first_use"]
        url = route_url(claim, index, path)
        label = "1 explicit reference" if count == 1 else f"{count:,} explicit references"
        evidence = f'{label} in the proof, including nested types. <a href="{url}" data-use="{path}">Inspect first use ↗</a>'
    return (
        '<div class="inputTrace"><p>Proposed premises · '
        + " · ".join(links)
        + "</p><p>"
        + evidence
        + "</p></div>"
    )


def render_pairs(statement, register, claim, index, routes):
    from .units import parse_units

    headers, rows = parse_units(register["excerpt"])
    by_id = {row[0]: row for row in rows}
    pairs = statement["pair_profiles"]
    if not pairs:
        return "<p>One report gives no pairs to compare.</p>"

    def link(span, label, kind):
        paths = [path for path in routes[span] if path.startswith("type/")]
        if len(paths) != 1:
            raise ValueError("A pair or source row requires one statement position")
        url = route_url(claim, index, paths[0])
        return f'<a href="{url}" data-{kind}-route="{paths[0]}">{html.escape(label)}</a>'

    groups = {}
    for pair in pairs:
        groups.setdefault(tuple(pair["matches"]), []).append(pair)
    total = sum(sum(flags) * len(group) for flags, group in groups.items())
    shared = len(pairs) - len(groups.get((False,) * (len(headers) - 1), []))
    parts = [
        "<h3>Which reports overlap?</h3>",
        f"<p>{shared} of {len(pairs)} pairs share at least one grouping ID. "
        f"Counting each matching column separately gives {total} matches. Each pair appears once below.</p>",
        "<p>Select a report ID to inspect its source tuple or a pair to inspect its match flags. "
        "The flags follow this column order — " + html.escape(", ".join(headers[1:])) + ".</p>",
    ]
    for flags in sorted(groups, key=lambda x: (sum(x), x), reverse=True):
        group = groups[flags]
        labels = [header for header, flag in zip(headers[1:], flags, strict=True) if flag]
        title = "Shared " + ", ".join(labels) if labels else "No shared grouping ID"
        parts.append(f"<details><summary>{html.escape(title)} · {len(group)}</summary><ul>")
        for pair in sorted(group, key=lambda x: (x["left"], x["right"])):
            left, right = pair["left"], pair["right"]
            first = link(str(tuple(by_id[left])), str(left), "report")
            second = link(str(tuple(by_id[right])), str(right), "report")
            trace = link(pair["lean"], f"Check pair {left}–{right}", "pair")
            values = [
                f"{h} {v}" for h, v, same in zip(headers[1:], by_id[left][1:], flags, strict=True) if same
            ]
            detail = " · " + html.escape(", ".join(values)) if values else ""
            parts.append(f"<li>Reports {first} and {second}{detail} · {trace}</li>")
        parts.append("</ul></details>")
    return "".join(parts)


def render(statement, linked, paper, place, routes, input_map=None, source_rows=None, datasets=None):
    def escape(key):
        return html.escape(statement[key])

    page = f"<p>{escape('text')}</p>"
    if "excerpt" in statement and "at" in statement and "end" in statement:
        location = f"{html.escape(paper['file'])} · lines {statement['at']}–{statement['end']}"
        page += f"<details><summary>Manuscript excerpt · {location}</summary><pre>{escape('excerpt')}</pre><p>The reading above is editorial.</p>"
        if paper["file"].endswith((".md", ".txt")):
            from urllib.parse import quote

            href = "original/" + quote(paper["file"], safe="")
            page += f'<p><a href="{href}" download>Download original manuscript</a> · SHA-256 <code>{html.escape(paper["sha256"])}</code></p>'
        page += "</details>"
    if "order_claim" in statement:
        result = statement["order_result"]
        (entry,) = [item for item in statement["alignment"] if item.get("order_check")]
        (path,) = [p for p in routes[entry["lean"]] if p.startswith("type/")]
        url = route_url(place[statement["id"]], linked[0], path)
        page += (
            f'<h3>Selected wording</h3><pre>{escape("excerpt")}</pre>'
            f'<p>Proposed reading · {html.escape(result["proposed"])}</p>'
            f'<p><a href="{url}" data-order-route="{path}">Inspect the exact verdict in Lean</a></p>'
            "<p>The author chose this formula. Check whether it captures the manuscript wording.</p>"
        )
    if "paired_counts" in statement:
        from .paired import ROLES

        paths = []
        for item in statement["alignment"]:
            (path,) = [p for p in routes[item["lean"]] if p.startswith("type/")]
            paths.append(path)
        picks = [statement["paired_counts"][role] for role in ROLES]
        model = dict(
            offsets=[p["offset"] for p in picks],
            counts=[int(p["digits"]) for p in picks],
            claim=place[statement["id"]],
            id=linked[0],
            paths=paths,
        )
        if statement.get("replacement_sensitivity"):
            model["replacements"] = True
        page += "<h3>Selected counts</h3>"
        for role, pick in zip(ROLES, picks, strict=True):
            i = place[pick["source"]]
            excerpt = paper["statements"][i]["excerpt"]
            start, end = pick["offset"], pick["offset"] + len(pick["digits"])
            page += (
                f'<details><summary>{role.title()} · {pick["digits"]}</summary>'
                f'<pre>{html.escape(excerpt[:start])}<mark>{pick["digits"]}</mark>{html.escape(excerpt[end:])}</pre>'
                f'<a href="#book=0&amp;claim={i}&amp;mode=article">Read passage →</a></details>'
            )
        page += f'<section data-paired="{html.escape(json.dumps(model))}">Checking paired counts…</section>'
    if "missed_detections" in statement:
        paths = []
        for item in statement["alignment"]:
            (path,) = [p for p in routes[item["lean"]] if p.startswith("type/")]
            paths.append(path)
        model = dict(statement["detection_model"], claim=place[statement["id"]], id=linked[0], paths=paths)
        page += (
            f'<section data-detections="{html.escape(json.dumps(model))}">Checking survey links…</section>'
        )
    if "subsets" in statement:
        from .subsets import render_subsets

        page += render_subsets(statement, paper, place, linked, routes, datasets)
    if "change_example" in statement:
        from .calibration import render_change

        page += render_change(statement, linked, place[statement["id"]], routes)
    links = table_routes(statement, routes)
    if "table" in statement:
        page += render_table(statement["table"], links, place[statement["id"]], linked[0] if linked else None)
    if statement.get("pair_index") and "units" in statement:
        register = paper["statements"][place[statement["units"]]]
        page += render_pairs(statement, register, place[statement["id"]], linked[0], routes)
    if source_rows and statement.get("from_records"):
        page += "<p>Select a fraction, percentage or sign to inspect its check. In <code>verified</code>, the first number is the cell index starting at zero, then the numerator and total. Read across each row from left to right.</p>"
        if statement.get("explain_weights"):
            page += render_weights(statement, place[statement["id"]], linked[0], routes)
    elif source_rows and statement.get("reversal"):
        page += "<p>Open the source lines to inspect the records used here. In Lean, Help and Back give the two switch limits. Unit gives the effect of one switch multiplied by Scale. The original order link checks that scaling loses no fraction.</p>"
    elif source_rows:
        page += "<p>Select a total to inspect its Lean check. In <code>audit</code> the six numbers are the table row and column, the two CSV records, the numerator and the total. The header is row zero and the leftmost pipe precedes column one.</p>"
    if source_rows:
        for label, lines in source_rows:
            page += f"<details><summary>{label} lines in Lean</summary>"
            for row in lines:
                text = html.escape(row["text"])
                location = (
                    "Header"
                    if row["line"] == 0
                    else ("Record " if label == "CSV" else "Line ") + str(row["line"])
                )
                url = route_url(place[statement["id"]], linked[0], row["route"])
                page += f'<p><a href="{url}" data-source-route="{row["route"]}">{location}</a> <code>{text}</code></p>'
            page += "</details>"
    if "frequencies" in statement:
        spec = statement["frequencies"]
        candidate = spec.get("local_candidate") is True
        origin = "Reference CSV" if candidate else "CSV source"
        note = (
            "This candidate comes from a local file. External links describe the reference dataset only."
            if candidate
            else "External files can change. The checks use the archived copy."
        )
        page += (
            f'<p><a href="datasets/{html.escape(spec["file"])}" download>Download audited CSV</a></p>'
            f'<details><summary>Dataset edition</summary><p><a href="{html.escape(spec["url"])}" target="_blank" rel="noopener noreferrer">{origin} ↗</a> · '
            f'<a href="{html.escape(spec["documentation"])}" target="_blank" rel="noopener noreferrer">Dataset documentation ↗</a></p>'
            f'<p>Archived CSV SHA-256</p><code>{html.escape(spec["sha256"])}</code>'
            f"<p>{note}</p></details>"
        )
    if "locator" in statement:
        page += source_link(statement["source"] if "source" in statement else paper["source"], statement)
    for ref in statement.get("rests_on", []):
        target = place[ref]
        title = html.escape(paper["statements"][target]["title"])
        page += f'<p>Uses <a href="#book=0&amp;claim={target}" data-pick="0,{target}">{title}</a></p>'
    labels = {
        "proof": "Argument",
        "evidence": "Evidence",
        "assumptions": "Assumptions",
        "scope": "Formal scope",
        "limit": "What remains open",
    }
    for key, label in labels.items():
        if statement.get(key):
            page += f"<p><strong>{label}.</strong> {escape(key)}</p>"
    if linked and statement.get("alignment"):
        page += "<details><summary>How the argument maps to Lean</summary>"
        if routes:
            page += "<p>The links trace Lean source fragments to positions in the archived statement and proof. The explanations are editorial.</p>"
        else:
            page += "<p>Proposed reading. These source fragments have no compiled position trace.</p>"
        page += "<dl>"
        for item in statement["alignment"]:
            span = item["lean"]
            page += f"<dt>{html.escape(item['meaning'])}</dt><dd><code>{html.escape(span)}</code>"
            if routes:
                if span not in routes:
                    raise ValueError(f"No trace for {span}")
                page += "<br>" + route_links(place[statement["id"]], linked[0], routes[span])
            if input_map and span in input_map:
                page += render_input(input_map[span], place[statement["id"]], linked[0], paper, place)
            page += "</dd>"
        page += "</dl></details>"
    if statement.get("challenge"):
        page += f"<details><summary>{escape('challenge')}</summary><p>{escape('answer')}</p></details>"
    return page


def init(out, paper=None, *, example=None):
    if example in (
        "drift",
        "transfer",
        "calibration",
        "weighing",
        "weighing-guided",
        "weighing-applied",
        "weighing-modules",
        "survey",
        "order",
        "identity",
        "samples",
        "models",
        "logged",
        "touching",
        "precision",
        "digits",
        "nearest",
        "tags",
        "probe-errors",
        "overlap",
        "ponds",
        "plots",
        "returned",
        "prevalence",
        "allocations",
        "admissions",
        "admissions-audit",
        "admissions-records",
        "admissions-coverage",
        "admissions-subsets",
        "admissions-linked",
        "reversals",
        "sensitivity",
        "replay",
        "echo",
        "units",
    ):
        import zipfile

        if paper:
            raise ValueError("Choose one article source")
        out = Path(out)
        out.mkdir(parents=True, exist_ok=True)
        if any(out.iterdir()):
            raise ValueError("Choose an empty directory")
        with zipfile.ZipFile(Path(__file__).with_name(example + ".zip")) as archive:
            archive.extractall(out)
        validate(out, packets=True)
        return
    if example == "expansion":
        if paper:
            raise ValueError("Choose one article source")
        from .bounds import edition

        root = Path(__file__).parent
        return edition(
            json.loads((root / "expansion.json").read_text()),
            out,
            records=json.loads((root / "expansion-proofs.json").read_text()),
        )
    if example == "mendel":
        if paper:
            raise ValueError("Choose one article source")
        root = Path(__file__).parent
        return build(
            json.loads((root / "mendel.json").read_text()),
            out,
            formal=json.loads((root / "mendel-proofs.json").read_text()),
        )
    if example is not None:
        raise ValueError("Unknown example")
    source = paper or Path(__file__).with_name("temperature.json")
    formal = None if paper else json.loads(Path(__file__).with_name("warming.json").read_text())
    build(json.loads(source.read_text()), out, formal=formal)


def build(paper, out, *, formal=None, manuscript=None, datasets=None, support=None):
    """formal maps statement ids to exported theorem records, one per linked statement."""
    out = Path(out)
    from .manuscript import book_source

    filename, header = book_source(paper["file"])
    if header and manuscript is None:
        raise ValueError("Use annotate with Markdown and plain text")
    offset = header.count(b"\n")
    statements = paper["statements"]
    place = {s["id"]: i for i, s in enumerate(statements)}
    if not statements or len(place) != len(statements):
        raise ValueError("Supply at least one statement and unique ids")
    formal = formal or {}
    if formal.keys() - place.keys():
        raise ValueError("Unknown statement for formal evidence")
    out.mkdir(parents=True)
    (out / "read").mkdir()
    if formal:
        (out / "terms").mkdir()
        (out / "lean").mkdir()

    def put(name, data):
        (out / name).write_bytes(data)
        return hashlib.sha256(data).hexdigest()

    def dump(name, value):
        return put(name, json.dumps(value, ensure_ascii=False, indent=1).encode())

    from .lean import module_links
    from .local_modules import dependencies, visible

    selected = [formal[s["id"]] for s in statements if s["id"] in formal]
    declarations = [dict(name=r["packet"]["name"], module=r["module"]) for r in selected]
    scopes = dependencies({r["module"]: r["source"] for r in selected}, support or {})
    for name, text in (support or {}).items():
        put("lean/" + name + ".lean", text.encode())
    traces = {}
    mappings = {}
    source_rows = {}
    tex, claims, terms, axioms = [], [], [], {}
    for s in statements:
        proof = None
        if manuscript is not None:
            line, end, quote = s["at"] + offset, s["end"] + offset, s["excerpt"]
            citation_line = line
        else:
            if "excerpt" in s or "frequencies" in s:
                raise ValueError("Use annotate to bind excerpts to an existing manuscript")
            line = len(tex) + 1
            quote = f"\\begin{{{s['kind']}}}[{s['title']}] {s['text']} \\end{{{s['kind']}}}"
            tex.extend(quote.split("\n"))
            end = len(tex)
            if s.get("proof"):
                proof = [len(tex) + 1, [1, 0, len(tex) + 1]]
                tex.extend(f"\\begin{{proof}} {s['proof']} \\end{{proof}}".split("\n"))
            citation_line = len(tex)
        cites = {str(place[r]): citation_line for r in s.get("rests_on", [])}
        ids = []
        if any("premises" in item for item in s.get("alignment", [])):
            if manuscript is None or s["id"] not in formal:
                raise ValueError("Input premises require an annotated formal statement")
        if s["id"] in formal:
            record = formal[s["id"]]
            packet = record["packet"]
            table = source_table(s, statements, place)
            if table is not None:
                source_rows[s["id"]] = input_routes(table, packet, datasets[table["frequencies"]["file"]])
            if "trace" in packet:
                traces[s["id"]] = source_routes(packet)
            mappings[s["id"]] = mapped_inputs(s, packet, traces.get(s["id"], {}))
            module = record["module"]
            if not module.isidentifier() or packet["name"] in axioms:
                raise ValueError("Expected a simple module name and distinct theorems")
            source = record["source"]
            dest = f"lean/{module}.lean"
            if (out / dest).exists() and (out / dest).read_text() != source:
                raise ValueError("Conflicting module sources")
            if not (out / dest).exists():
                put(dest, source.encode())
            ids.append(len(terms))
            raw = json.dumps(packet, ensure_ascii=False).encode()
            put(f"terms/{ids[0]}.gz", gzip.compress(raw, mtime=0))
            axioms[packet["name"]] = record["axioms"]
            terms.append(
                dict(
                    name=packet["name"],
                    module=module,
                    title=s["title"],
                    scope=s["scope"],
                    claim=s["id"],
                    at=line,
                    hash=record["olean_sha"],
                    sha=hashlib.sha256(raw).hexdigest(),
                    line=record["line"],
                    dep=record["dep"],
                    path=record["path"],
                    source=filename,
                    quote=quote,
                    size=packet["expanded"][packet["value"]],
                    spot=[1, 0, line],
                    links=module_links(packet, visible(declarations, scopes[module])),
                )
            )
            if s.get("alignment"):
                for item in s["alignment"]:
                    if packet["lean"].count(item["lean"]) != 1:
                        raise ValueError("Missing or ambiguous source span")
        claims.append(
            dict(
                id=s["id"],
                number=s["number"],
                kind=s["kind"],
                title=s["title"],
                scope=s.get("scope", ""),
                line=line,
                end=end,
                spot=[1, 0, line],
                ids=ids,
                cites=cites,
                used=[],
                proof=proof,
            )
        )
    for i, c in enumerate(claims):
        for j in c["cites"]:
            claims[int(j)]["used"].append(i)
    if datasets:
        (out / "datasets").mkdir()
        for name, raw in datasets.items():
            if Path(name).name != name or not name.endswith(".csv"):
                raise ValueError("Expected a CSV filename")
            put("datasets/" + name, raw)
    if header:
        (out / "original").mkdir()
        put("original/" + paper["file"], manuscript.raw)
    source = put(
        filename, header + manuscript.raw if manuscript is not None else ("\n".join(tex) + "\n").encode()
    )
    editions = {filename: {"source": source}}
    for i, (s, c) in enumerate(zip(statements, claims)):
        page = put(
            f"read/0-{i}.html",
            render(
                s,
                c["ids"],
                paper,
                place,
                traces.get(s["id"]),
                mappings.get(s["id"]),
                source_rows.get(s["id"]),
                datasets,
            ).encode(),
        )
        editions[f"0-{i}"] = dict(
            source=source, claim=c["id"], lines=[c["line"], c["end"]], links=c["ids"], html=page
        )
    dump("read/editions.json", editions)
    dump("books.json", [dict(file=filename, sha=source, claims=claims, passages=[])])
    index = dump("atlas.json", terms)
    config = dict(
        schema="ProofAtlas/2",
        name=paper["name"],
        key=paper["key"],
        pdf=False,
        story=[
            dict(
                title=paper["name"],
                question=paper["question"],
                lead=paper["lead"],
                start=paper.get("start", len(claims) - 1),
                groups=paper["groups"],
            )
        ],
    )
    if terms:
        versions = {r["version"] for r in formal.values()}
        if len(versions) != 1:
            raise ValueError("Use one Lean version per edition")
        config["lean"] = versions.pop()
        config["pins"] = {"axioms": dump("axioms.json", dict(index=index, axioms=axioms))}
    if "bounds" in paper:
        config["pins"]["bounds"] = dump("bounds.json", paper["bounds"])
    if manuscript is not None:
        config.setdefault("pins", {})["annotations"] = dump("annotations.json", paper)
    dump("atlas.config.json", config)
    validate(out, packets=True)
