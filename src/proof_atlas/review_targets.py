"""Check coordinates in mixed browser exports without grading the reviewer."""

import json
from pathlib import Path

from . import premises
from .citation_links import support_pin
from .context import inspect_route
from .project import validate
from .replay import canonical, sha


def browser_hash(data):
    return sha(json.dumps(data, ensure_ascii=False, separators=(",", ":"), allow_nan=False).encode())


def match(note, expected):
    if any(key not in note or canonical(note[key]) != canonical(value) for key, value in expected.items()):
        raise ValueError("Review differs from the indexed target")


def unique(items, key, value):
    positions = [i for i, item in enumerate(items) if item[key] == value]
    if len(positions) != 1:
        raise ValueError(f"Expected one matching {key}")
    return positions[0]


def article(root, book_id, book, items, origin, note, prefix):
    if note["status"] not in ("Uncertain", "Supported as stated", "Partial support", "Unsupported"):
        raise ValueError("Unknown evidence judgment")
    claim = items[origin]
    cited = note["cited"]
    target = unique(items, "id", cited) if cited is not None else None
    if target is not None and str(target) not in claim["cites"]:
        raise ValueError("No matching article citation")
    context = dict(
        kind="article-evidence",
        article=book["file"],
        manuscript=book["sha"],
        claim=claim["id"],
        cited=cited,
        citationLine=claim["cites"][str(target)] if target is not None else None,
    )
    for field, i in (("origin", origin), ("target", target)):
        if i is None:
            continue
        item = items[i]
        html = (root / f"read/{book_id}-{i}.html").read_bytes().decode("utf-8-sig")
        # JavaScript enumerates the integer keys of a citation object in numeric order.
        cites = dict(sorted(item["cites"].items(), key=lambda entry: int(entry[0])))
        context[field] = browser_hash(
            [
                item["id"],
                item["kind"],
                item["title"],
                item["number"],
                item["line"],
                item["end"],
                item["ids"],
                cites,
                html,
            ]
        )
    expected = prefix + "article-evidence/" + browser_hash(context)
    match(note, dict(context, key=expected))
    if target is None and "target" in note:
        raise ValueError("Unexpected cited statement")
    return "citation" if target is not None else "statement"


def correspondence(root, terms, book, item, note, prefix):
    if note["status"] not in ("Needs review", "Verified by reviewer", "Partial correspondence", "Disputed"):
        raise ValueError("Unknown correspondence judgment")
    if any(k in note for k in ("clause", "interpretation", "clauseText")):
        raise ValueError("Clause-specific reviews require the original reader")
    candidates = [
        i for i in item["ids"] if terms[i]["name"] == note["name"] and terms[i]["sha"] == note["packetHash"]
    ]
    if len(candidates) != 1:
        raise ValueError("Missing or ambiguous reviewed declaration")
    i = candidates[0]
    term = terms[i]
    key = prefix + book["sha"] + "/" + item["id"] + "/" + term["sha"]
    match(
        note,
        dict(
            key=key,
            moduleHash=term["hash"],
            path=term["path"],
            source=term["source"],
            line=term["at"],
            excerpt=term["quote"],
            termScope=term["scope"],
            claimScope=item.get("scope", ""),
        ),
    )
    if note.get("inspectedPath") is not None:
        if not isinstance(note["inspectedPath"], str):
            raise ValueError("Expected a Lean bookmark")
        inspect_route(root, i, note["inspectedPath"])
    return "correspondence"


def check_reviews(project, files, report_file=None):
    root = Path(project)
    rows = {r["path"]: r["sha256"] for r in validate(root, packets=True)}
    config = json.loads((root / "atlas.config.json").read_bytes())
    pin = support_pin(root, rows)
    prefix = premises.review_prefix(root, config)
    books = json.loads((root / "books.json").read_bytes())
    terms = json.loads((root / "atlas.json").read_bytes())
    seen = set()
    counts = {}
    evidence = None
    for file in files:
        notes = json.loads(Path(file).read_bytes())
        if not isinstance(notes, list) or not notes:
            raise ValueError("Expected a nonempty browser review export")
        for note in notes:
            if not isinstance(note, dict) or not all(
                isinstance(note.get(k), str) and note[k].strip()
                for k in ("id", "date", "reviewer", "reason", "name", "key", "article", "status")
            ):
                raise ValueError("Incomplete browser review")
            if note["id"] in seen:
                raise ValueError("Repeated review")
            seen.add(note["id"])
            if note.get("supportPlan") != pin or not note["key"].startswith(prefix):
                raise ValueError("Review belongs to another project or support plan")
            b = unique(books, "file", note["article"])
            book = books[b]
            items = book["claims"] + book["passages"]
            if note.get("kind") == "premise":
                if evidence is None:
                    evidence = premises.evidence(root, report_file)
                premises.selection(note, *evidence[:4], root, evidence[4])
                kind = "premise"
            else:
                i = unique(items, "id", note["claim"])
                if note.get("kind") == "article-evidence":
                    kind = article(root, b, book, items, i, note, prefix)
                elif "kind" not in note:
                    kind = correspondence(root, terms, book, items[i], note, prefix)
                else:
                    raise ValueError("Unknown review kind")
            counts[kind] = counts.get(kind, 0) + 1
    if not seen:
        raise ValueError("No reviews supplied")
    return dict(
        checked=len(seen),
        targets=counts,
        support_plan=pin,
        scope="Review coordinates only. Verdicts, authorship, independence and saved navigation URLs are unverified.",
    )
