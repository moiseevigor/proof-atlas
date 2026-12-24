"""Reconstruct the article and hypothesis coordinates of exported local judgments."""

import json
from pathlib import Path
import re

from .project import validate
from .replay import canonical, checked_report, sha

STATUSES = ("Uncertain", "Explicit assumption", "Derived in passage", "Partial match", "Conflict")
MISSING = "No passage located"


def indexed(items, position):
    if type(position) is not int or not 0 <= position < len(items):
        raise ValueError("Invalid review index")
    return items[position]


def coordinates(note, books, terms, report, report_hash, project, prefix):
    b, c, i = note["book"], note["claim"], note["termIndex"]
    book = indexed(books, b)
    items = book["claims"] + book["passages"]
    claim = indexed(items, c)
    term = indexed(terms, i)
    if i not in claim["ids"]:
        raise ValueError("Declaration outside the reviewed statement")
    route = note["route"]
    inputs = report["results"][i]["inputs"]
    row = next((x for x in inputs if x["route"] == route), None)
    if not row or row["instance"] or not row["proposition"]:
        raise ValueError("Expected a reported non-instance hypothesis")
    p = note["passage"]
    start = end = passage_id = None
    quote = ""
    if type(p) is int and p == -1:
        if note["status"] != MISSING:
            raise ValueError("A judgment about support requires a passage")
    else:
        item = indexed(items, p)
        start, end = note["start"], note["end"]
        if (
            note["status"] not in STATUSES
            or type(start) is not int
            or type(end) is not int
            or not item["line"] <= start <= end <= item["end"]
        ):
            raise ValueError("Invalid manuscript lines or assessment")
        passage_id = item["id"]
        raw = (project / book["file"]).read_bytes()
        if sha(raw) != book["sha"]:
            raise ValueError("Manuscript digest mismatch")
        lines = re.split(r"\r?\n", raw.decode("utf-8-sig"))
        quote = "\n".join(lines[start - 1 : end])
        if not quote.strip() or end > len(lines):
            raise ValueError("Empty or missing passage")
    # Keep this order identical to the browser selection key.
    expected = dict(
        kind="premise",
        book=b,
        claim=c,
        termIndex=i,
        route=route,
        article=book["file"],
        manuscript=book["sha"],
        statement=claim["id"],
        declaration=term["name"],
        packet=term["sha"],
        report=report_hash,
        domain=row["display"],
        passage=p,
        passageId=passage_id,
        start=start,
        end=end,
        quote=quote,
    )
    encoded = json.dumps(list(expected.values()), ensure_ascii=False, separators=(",", ":")).encode()
    expected["key"] = prefix + sha(encoded)
    return expected


def selection(note, books, terms, report, report_hash, project, prefix):
    pin = re.search(r"-v2/([0-9a-f]{64})/premise/$", prefix)
    if note.get("supportPlan") != (pin.group(1) if pin else None):
        raise ValueError("Hypothesis review belongs to another support plan")
    expected = coordinates(note, books, terms, report, report_hash, project, prefix)
    if any(note[k] != v or type(note[k]) is not type(v) for k, v in expected.items()):
        raise ValueError("Review differs from the selected hypothesis or passage")
    return expected


def review_prefix(project, config):
    """Match the browser namespace after edition validation."""
    base = "atlas-" + config["key"]
    pin = config.get("pins", {}).get("annotations")
    if pin:
        raw = (Path(project) / "annotations.json").read_bytes()
        if sha(raw) != pin:
            raise ValueError("Annotation plan differs from its pin")
        from .citation_links import binds_support

        if binds_support(json.loads(raw)):
            return base + "-v2/" + pin + "/"
    return base + "-v1/"


def evidence(project, report_file):
    project = Path(project)
    manifest = validate(project, packets=True)
    config = json.loads((project / "atlas.config.json").read_bytes())
    if "replayEvidence" in config:
        if report_file:
            raise ValueError("Use the attached report for this edition")
        report = json.loads(config["replayEvidence"]["report"])
    elif report_file:
        report = checked_report(project, manifest, json.loads(Path(report_file).read_bytes()))
    else:
        raise ValueError("Supply the classified replay with --report")
    if not report.get("classifier_sha256"):
        raise ValueError("Expected a classified replay")
    report_hash = sha(canonical(report))
    books = json.loads((project / "books.json").read_bytes())
    terms = json.loads((project / "atlas.json").read_bytes())
    prefix = review_prefix(project, config) + "premise/"
    return books, terms, report, report_hash, prefix


def reviewed(project, files, books, terms, report, report_hash, prefix):
    groups = {}
    seen = set()
    skipped = 0
    for file in files:
        notes = json.loads(Path(file).read_bytes())
        if not isinstance(notes, list):
            raise ValueError("Expected a JSON review export")
        for note in notes:
            if not isinstance(note, dict):
                raise ValueError("Malformed review")
            if note.get("kind") != "premise":
                skipped += 1
                continue
            context = selection(note, books, terms, report, report_hash, project, prefix)
            fields = {k: note[k] for k in ("reviewer", "reason", "status", "date")}
            if any(not isinstance(v, str) or not v.strip() for v in fields.values()):
                raise ValueError("Incomplete review")
            if not isinstance(note["id"], str) or not note["id"]:
                raise ValueError("Missing review identifier")
            identity = (context["key"], note["id"])
            if identity in seen:
                raise ValueError("Repeated review")
            seen.add(identity)
            group = groups.setdefault(context["key"], dict(**context, notes=[]))
            group["notes"].append(fields)
    if not groups and files:
        raise ValueError("No premise reviews found")
    for group in groups.values():
        group["disagreement"] = len({n["status"] for n in group["notes"]}) > 1
    return dict(
        scope="Coordinates checked. Judgments, authorship and independence remain unverified.",
        skipped=skipped,
        selections=list(groups.values()),
    )


def check_premises(project, files, report_file=None):
    if not files:
        raise ValueError("No premise reviews found")
    return reviewed(Path(project), files, *evidence(project, report_file))
