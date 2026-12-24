"""Elicit interpretations before revealing an edition's proposed comparisons."""

from collections import Counter
import html
import json
from pathlib import Path
from string import Template
import tempfile
from urllib.parse import urlencode

from .draft import EDITOR
from .manuscript import annotate, book_source
from .orders import comparison
from .separation import nearest, describe
from .project import build, validate, verify_packet
from .replay import canonical, sha
from .strata import parse_table
from .tracing import source_routes

SCHEMA = "ProofAtlas/order-reading/1"


def inventory(root):
    root = Path(root)
    validate(root, packets=True)
    path = root / "annotations.json"
    if not path.is_file():
        raise ValueError("Select an annotated count comparison")
    plan = json.loads(path.read_bytes())
    claims = plan["statements"]
    ids = {s["id"]: s for s in claims}
    prompts = []
    indexes = []
    for i, claim in enumerate(claims):
        if "order_claim" not in claim:
            continue
        table = ids[claim["strata"]]
        headers, rows = parse_table(table["excerpt"])
        prompts.append(
            dict(
                item=len(prompts) + 1,
                at=claim["at"],
                end=claim["end"],
                excerpt=claim["excerpt"],
                headers=headers,
                rows=[label for label, _ in rows],
            )
        )
        indexes.append(i)
    if not prompts:
        raise ValueError("No order_claim comparisons in this edition")
    pins = [sha((root / name).read_bytes()) for name in ("annotations.json", "atlas.json", "books.json")]
    key = sha(canonical([SCHEMA, pins, prompts]))
    return plan, indexes, dict(schema=SCHEMA, edition=key, prompts=prompts)


def review_orders(project, output):
    _, _, payload = inventory(project)
    page = Template((EDITOR / "reading.html").read_text()).substitute(
        css=(EDITOR / "reading.css").read_text(),
        js=(EDITOR / "reading.js").read_text(),
        data=json.dumps(payload).replace("<", r"\u003c"),
    )
    with Path(output).open("x", encoding="utf-8") as file:
        file.write(page)


def validate_answer(answer, prompt):
    if (
        not isinstance(answer, dict)
        or set(answer) != {"item", "reading", "phrase", "reason"}
        or type(answer["item"]) is not int
        or answer["item"] != prompt["item"]
    ):
        raise ValueError("Invalid interpretation fields")
    phrase = answer["phrase"]
    if not isinstance(phrase, str) or not phrase.strip() or phrase not in prompt["excerpt"]:
        raise ValueError("Cite exact words in the reviewed passage")
    if not isinstance(answer["reason"], str) or not answer["reason"].strip():
        raise ValueError("Explain each interpretation")
    spec = answer["reading"]
    if spec in ("ambiguous", "other"):
        return
    if not isinstance(spec, dict) or set(spec) != {"target", "sign"} or spec["sign"] not in ("<", "=", ">"):
        raise ValueError("Invalid comparison")
    target = spec["target"]
    if target not in ("each", "pooled", "common") and not (
        type(target) is int and 0 <= target < len(prompt["rows"])
    ):
        raise ValueError("Unknown row or comparison")


def routes(root, terms, claim, number, folder, entries):
    (i,) = [j for j, t in enumerate(terms) if t["claim"] == claim["id"]]
    packet = verify_packet(root / f"terms/{i}.gz", terms[i], terms)
    paths = source_routes(packet)
    result = []
    for entry in entries:
        (path,) = [p for p in paths[entry["lean"]] if p.startswith("type/")]
        result.append(
            dict(
                packet=terms[i]["sha"],
                route=path,
                link=folder
                + "/#"
                + urlencode(dict(book=0, claim=number, id=i, mode="lean", view="tree", route=path)),
            )
        )
    return result


def route(root, terms, claim, number, folder):
    (entry,) = [e for e in claim["alignment"] if e.get("order_check")]
    return routes(root, terms, claim, number, folder, [entry])[0]


def compare_orders(project, reviews, *, site=None, compile_sources=False, lean="lean"):
    if compile_sources and not site:
        raise ValueError("Supply --site to keep the compiled comparisons")
    root = Path(project)
    plan, indexes, payload = inventory(root)
    terms = json.loads((root / "atlas.json").read_bytes())
    statements = plan["statements"]
    by_id = {s["id"]: s for s in statements}
    rows = []
    for i in indexes:
        claim = statements[i]
        rows.append(
            dict(
                index=i,
                excerpt=claim["excerpt"],
                at=claim["at"],
                author=claim["order_claim"],
                result=claim["order_result"],
                evidence=route(root, terms, claim, i, "original"),
                reviews=[],
            )
        )
    separations = {}
    seen = set()
    counts = Counter()
    for path in reviews:
        record = json.loads(Path(path).read_bytes())
        if (
            not isinstance(record, dict)
            or set(record) != {"schema", "edition", "reviewer", "answers"}
            or any(record[k] != payload[k] for k in ("edition", "schema"))
        ):
            raise ValueError("Return does not match the reviewed edition")
        reviewer = record["reviewer"]
        if not isinstance(reviewer, str) or not reviewer.strip() or reviewer.strip().casefold() in seen:
            raise ValueError("Use a distinct reviewer code per return")
        seen.add(reviewer.strip().casefold())
        answers = record["answers"]
        if not isinstance(answers, list) or len(answers) != len(rows):
            raise ValueError("Expected one answer per passage")
        for row, prompt, answer in zip(rows, payload["prompts"], answers, strict=True):
            validate_answer(answer, prompt)
            spec = answer["reading"]
            item = dict(reviewer=reviewer, **answer)
            if isinstance(spec, dict):
                claim = statements[row["index"]]
                headers, data = parse_table(by_id[claim["strata"]]["excerpt"])
                result, _ = comparison(
                    spec, headers, data, standardized=True, records=bool(claim.get("from_records"))
                )
                item["result"] = result
                item["status"] = "same" if spec == row["author"] else "different"
                if item["status"] == "different":
                    item["verdict_changed"] = result["verdict"] != row["result"]["verdict"]
                    if not item["verdict_changed"]:
                        key = (row["index"], spec["target"], spec["sign"])
                        if key not in separations:
                            separations[key] = dict(witness=nearest(headers, data, row["author"], spec))
                        item["separation"] = separations[key]
                    counts[
                        "different_verdict" if item["verdict_changed"] else "same_verdict_different_formula"
                    ] += 1
            else:
                item["status"] = spec
            counts[item["status"]] += 1
            row["reviews"].append(item)
    if not seen:
        raise ValueError("Supply at least one review")
    report = dict(
        edition=payload["edition"],
        reviewers=len(seen),
        counts=dict(counts),
        passages=rows,
        scope="Agreement compares formulas. Review codes and explanations are self-reported. Arithmetic does not validate wording.",
    )
    if site:
        write_site(root, Path(site), plan, report, compile_sources, lean)
    return report


def alternatives(root, plan, report, work, lean):
    """Compile each distinct disputed formula once, with its original table and source."""
    claims = plan["statements"]
    by_id = {s["id"]: s for s in claims}
    inputs = []
    tables = {}
    pending = {}
    checks = {}
    for row in report["passages"]:
        original = claims[row["index"]]
        table = by_id[original["strata"]]
        for item in row["reviews"]:
            if item["status"] != "different":
                continue
            spec = item["reading"]
            key = (row["index"], spec["target"], spec["sign"])
            if key in pending:
                pending[key][1].append(item)
                continue
            if table["id"] not in tables:
                ref = f"table-{len(tables)}"
                tables[table["id"]] = ref
                entry = dict(
                    id=ref,
                    number=str(len(inputs) + 1),
                    title="Original counts",
                    kind="observation",
                    text="The two columns show counts over totals.",
                    excerpt=table["excerpt"],
                    at=table["at"],
                )
                if "frequencies" in table:
                    entry["frequencies"] = table["frequencies"]
                    name = table["frequencies"]["file"]
                    (work / name).write_bytes((root / "datasets" / name).read_bytes())
                inputs.append(entry)
            index = len(inputs)
            pending[key] = (index, [item])
            entry = dict(
                id=f"reading-{index}",
                number=str(index + 1),
                excerpt=original["excerpt"],
                at=original["at"],
                strata=tables[table["id"]],
                order_claim=spec,
                standardize=spec["target"] == "common",
            )
            if original.get("from_records"):
                entry["from_records"] = True
            inputs.append(entry)
            if "separation" in item:
                position = len(inputs)
                checks[position] = item["separation"]
                inputs.append(
                    dict(
                        id=f"separation-{position}",
                        number=str(position + 1),
                        excerpt=original["excerpt"],
                        at=original["at"],
                        separation=dict(table=tables[table["id"]], author=row["author"], reader=spec),
                    )
                )
    if not pending:
        return
    filename = plan["file"]
    _, prefix = book_source(filename)
    file = work / filename
    file.write_bytes((root / "original" / filename if prefix else root / filename).read_bytes())
    recipe = work / "plan.json"
    recipe.write_bytes(
        canonical(
            dict(
                file=filename,
                sha256=plan["sha256"],
                key="readings-" + sha(canonical(inputs))[:20],
                name="Alternative readings",
                lead="Readers proposed these comparisons. Whether the words express them requires review.",
                question="What follows under each proposed interpretation?",
                groups=[[0, "Counts and readings", ""]],
                statements=inputs,
            )
        )
    )
    dest = work / "alternatives"
    annotate(file, recipe, dest, compile_sources=True, lean=lean)
    validate(dest, packets=True)
    terms = json.loads((dest / "atlas.json").read_bytes())
    compiled = json.loads((dest / "annotations.json").read_bytes())["statements"]
    for index, items in pending.values():
        claim = compiled[index]
        evidence = route(dest, terms, claim, index, "alternatives")
        for item in items:
            if claim["order_result"] != item["result"]:
                raise ValueError("Rebuilt comparison disagrees with review")
            item["evidence"] = evidence
    for index, check in checks.items():
        claim = compiled[index]
        if check["witness"] != claim["separation_result"]:
            raise ValueError("Rebuilt separation disagrees with review")
        entries = claim["alignment"]
        links = routes(dest, terms, claim, index, "alternatives", entries)
        check["evidence"] = [
            dict(label=entry["meaning"], **link) for entry, link in zip(entries, links, strict=True)
        ]
    return dest


def overview(report):
    e = html.escape

    def link(evidence, label):
        return f'<a href="{e(evidence["link"])}" target="_blank" rel="noopener">{label} ↗</a>'

    parts = [
        '<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">',
        "<title>Comparison of readings</title><style>",
        (EDITOR / "reading.css").read_text(),
        '</style><body class="atlas_reading"><main><p>Proof Atlas · Private review</p><h1>Comparison of readings</h1>',
        f'<p>{e(report["scope"])}</p>',
    ]
    counts = report["counts"]
    for key, label in [
        ("same", "Same formula"),
        ("different", "Different formula"),
        ("ambiguous", "Ambiguous"),
        ("other", "No suitable formula"),
    ]:
        parts.append(f"<span>{label} · {counts.get(key,0)}</span> ")
    parts.append(
        f'<p>Among different formulas, {counts.get("different_verdict",0)} changed the verdict and {counts.get("same_verdict_different_formula",0)} preserved it.</p>'
    )
    for i, row in enumerate(report["passages"], 1):
        parts.append(
            f'<section><h2>Passage {i} · line {row["at"]}</h2><blockquote>{e(row["excerpt"])}</blockquote>'
        )
        r = row["result"]
        parts.append(f'<h3>Author</h3><p>{e(r["proposed"])} · {e(r["verdict"])}<br>{e(r["detail"])}</p>')
        parts.append(link(row["evidence"], "Inspect archived proof"))
        for item in row["reviews"]:
            parts.append(f'<hr><h3>Reader {e(item["reviewer"])}</h3>')
            status = item["status"]
            if status == "different":
                r = item["result"]
                label = "Verdict changed" if item["verdict_changed"] else "Same verdict, different formula"
                parts.append(
                    f'<p><strong>{label}</strong></p><p>{e(r["proposed"])} · {e(r["verdict"])}<br>{e(r["detail"])}</p>'
                )
                parts.append(
                    link(item["evidence"], "Inspect newly compiled proof")
                    if "evidence" in item
                    else "<p>Arithmetic only. No alternative proof compiled.</p>"
                )
                if "separation" in item:
                    check = item["separation"]
                    parts.append(
                        "<h3>One hypothetical change</h3><p>" + e(describe(check["witness"])) + "</p>"
                    )
                    parts.append(
                        "<p>All denominators and other cells stay fixed. This is a test of the formulas, not a correction to the observations.</p>"
                    )
                    if check.get("evidence"):
                        parts.append("<details><summary>Inspect the single-cell checks in Lean</summary>")
                        for proof in check["evidence"]:
                            parts.append("<p>" + link(proof, e(proof["label"])) + "</p>")
                        parts.append("</details>")
            else:
                parts.append(
                    "<p>"
                    + {
                        "same": "Same formula as the author",
                        "ambiguous": "Ambiguous wording",
                        "other": "No suitable formula",
                    }[status]
                    + "</p>"
                )
            parts.append(f'<blockquote>{e(item["phrase"])}</blockquote><p>{e(item["reason"])}</p>')
        parts.append("</section>")
    return "".join(parts) + "</main></body></html>"


def write_site(root, out, plan, report, compile_sources, lean):
    if out.exists() or root.resolve() in out.resolve().parents:
        raise ValueError("Choose a new site outside the edition")
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        work = Path(tmp)
        site = work / "site"
        build(root, site / "original")
        if compile_sources:
            alt = alternatives(root, plan, report, work, lean)
            if alt:
                build(alt, site / "alternatives")
        (site / "report.json").write_bytes(canonical(report))
        (site / "index.html").write_text(overview(report), encoding="utf-8")
        site.rename(out)
