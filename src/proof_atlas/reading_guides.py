"""Validate editorial notes separately from reader judgments."""

import json
from pathlib import Path

from .premises import coordinates, review_prefix
from .replay import canonical, sha


def attached_guide(evidence):
    if "guide" not in evidence and "guide_sha256" not in evidence:
        return None
    raw = evidence.get("guide")
    if not isinstance(raw, str) or sha(raw.encode()) != evidence.get("guide_sha256"):
        raise ValueError("Reading guide digest mismatch")
    guide = json.loads(raw)
    if (
        not isinstance(guide, dict)
        or guide.get("report") != evidence["sha256"]
        or not isinstance(guide.get("entries"), list)
    ):
        raise ValueError("Reading guide belongs to another replay")
    return guide


def check_guide(root, config, report, guide):
    books = json.loads((root / "books.json").read_bytes())
    terms = json.loads((root / "atlas.json").read_bytes())
    return reading_guide(
        guide, root, books, terms, report, sha(canonical(report)), review_prefix(root, config) + "premise/"
    )


def reading_guide(guide, project, books, terms, report, digest, prefix):
    if not report.get("classifier_sha256"):
        raise ValueError("A reading guide requires classified inputs")
    if (
        not isinstance(guide, dict)
        or set(guide) - {"entries", "report", "steps", "applications", "bridge", "alternative", "counterexamples", "grid", "answers", "measurement", "recorded"}
        or guide.get("report") != digest
        or not isinstance(guide.get("entries"), list)
    ):
        raise ValueError("Expected a reading guide for this classified report")
    check_applications(guide.get("applications", []), project, books, terms, report)
    check_steps(guide.get("steps", []), books, terms, report)
    entries = {}
    for entry in guide["entries"]:
        fields = (
            "article",
            "statement",
            "declaration",
            "route",
            "domain",
            "source",
            "quote",
            "explanation",
            "question",
        )
        if not isinstance(entry, dict) or not all(
            isinstance(entry.get(k), str) and entry[k].strip() for k in fields
        ):
            raise ValueError("Missing guide text or reference")

        if set(entry) != {*fields, "start", "end"}:
            raise ValueError("Unexpected guide fields")

        def index(items, field, target):
            matches = [i for i, item in enumerate(items) if item[field] == entry[target]]
            if len(matches) != 1:
                raise ValueError("Missing or ambiguous guide " + target)
            return matches[0]

        b = index(books, "file", "article")
        items = books[b]["claims"] + books[b]["passages"]
        c = index(items, "id", "statement")
        candidates = [i for i in set(items[c]["ids"]) if terms[i]["name"] == entry["declaration"]]
        if len(candidates) != 1:
            raise ValueError("Missing or ambiguous guide declaration")
        i = candidates[0]
        p = index(items, "id", "source")
        note = dict(
            book=b,
            claim=c,
            termIndex=i,
            route=entry["route"],
            passage=p,
            start=entry.get("start"),
            end=entry.get("end"),
            status="Uncertain",
        )
        target = coordinates(note, books, terms, report, digest, project, prefix)
        key = b, c, i, entry["route"]
        if key in entries or any(entry[k] != target[k] for k in ("quote", "domain")):
            raise ValueError("Duplicate or mismatched guide entry")
        entries[key] = dict(
            passage=p,
            key=target["key"],
            **{k: entry[k] for k in ("source", "start", "end", "quote", "explanation", "question")},
        )
    if "grid" in guide:
        from .grids import validate as validate_grid

        validate_grid(terms, report, guide["grid"])
    if "answers" in guide:
        from .answers import validate as validate_answers

        validate_answers(guide)
    if "measurement" in guide:
        from .measurements import validate as validate_measurement

        validate_measurement(guide, terms)
    if "recorded" in guide:
        from .run_archive import validate as validate_run

        validate_run(guide)
    if "counterexamples" in guide:
        from .counterexamples import validate as validate_cases

        validate_cases(terms, report, guide["counterexamples"])
    if "alternative" in guide:
        from .alternatives import validate

        validate(project, terms, report, guide["alternative"])
    if "bridge" in guide:
        from .bridges import validate_bridge

        validate_bridge(guide["bridge"], guide["entries"], terms, report)
    return entries


def check_steps(steps, books, terms, report):
    """Bind editorial reasoning to a specific article placement and proof-body occurrences."""
    if not isinstance(steps, list) or (steps and not report.get("helper_details_sha256")):
        raise ValueError("Worked steps require a detailed helper report")
    seen = set()
    for step in steps:
        fields = {
            "article",
            "statement",
            "declaration",
            "question",
            "explanation",
            "limit",
            "check",
            "answer",
        }
        if (
            not isinstance(step, dict)
            or set(step) != fields | {"references"}
            or any(not isinstance(step[k], str) or not step[k].strip() for k in fields)
            or not isinstance(step["references"], list)
            or not step["references"]
        ):
            raise ValueError("Missing or invalid worked step fields")
        ids = [
            i
            for book in books
            if book["file"] == step["article"]
            for item in book["claims"] + book["passages"]
            if item["id"] == step["statement"]
            for i in set(item["ids"])
            if terms[i]["name"] == step["declaration"]
        ]
        if len(ids) != 1:
            raise ValueError("Missing or ambiguous worked step declaration")
        key = step["article"], step["statement"], ids[0]
        if key in seen:
            raise ValueError("Duplicate worked step")
        seen.add(key)
        row = report["results"][ids[0]]
        hits = {
            hit["route"]: (hit, detail)
            for hit, detail in zip(row["helpers"], row["helper_details"], strict=True)
        }
        routes = set()
        for ref in step["references"]:
            if (
                not isinstance(ref, dict)
                or set(ref) != {"name", "route", "module", "label"}
                or any(not isinstance(v, str) or not v.strip() for v in ref.values())
            ):
                raise ValueError("Invalid worked step reference")
            route = ref["route"]
            if route in routes or route.split("/")[0] != "value" or route not in hits:
                raise ValueError("Duplicate or unknown worked step proof route")
            routes.add(route)
            hit, detail = hits[route]
            if (
                hit["name"] != ref["name"]
                or detail["module"] != ref["module"]
                or detail.get("outside_scan")
                or not detail["source"]
                or detail["internal"]
            ):
                raise ValueError("Worked step needs a matching source declaration in a scanned module")


def check_applications(notes, root, books, terms, report):
    """Match editorial explanations to an applied hypothesis on a direct citation."""
    from .citations import compare
    from .calls import arguments
    from .project import verify_packet

    if not isinstance(notes, list) or (notes and not report.get("call_checker_sha256")):
        raise ValueError("Applied hypotheses require a call type report")
    seen = set()
    fields = {
        "article",
        "statement",
        "cited",
        "caller",
        "callee",
        "argument",
        "expected",
        "quote",
        "question",
        "explanation",
        "limit",
        "check",
        "answer",
    }
    for note in notes:
        if (
            not isinstance(note, dict)
            or set(note) != fields
            or not all(isinstance(s, str) and s.strip() for s in note.values())
        ):
            raise ValueError("Missing or invalid application guide fields")
        key = tuple(note[k] for k in ("article", "statement", "cited", "caller", "argument"))
        if key in seen:
            raise ValueError("Duplicate application guide")
        seen.add(key)
        (book,) = [b for b in books if b["file"] == note["article"]]
        items = book["claims"] + book["passages"]
        (item,) = [c for c in items if c["id"] == note["statement"]]
        (target,) = [c for i, c in enumerate(items) if c["id"] == note["cited"] and str(i) in item["cites"]]
        lines = (root / book["file"]).read_bytes().decode().split("\n")
        if "\n".join(lines[item["line"] - 1 : item["end"]]).count(note["quote"]) != 1:
            raise ValueError("Missing or ambiguous application quotation")
        (step,) = compare(terms, item["ids"], target["ids"])["proof"]
        i, j = step["origin"], step["target"]
        if terms[i]["name"] != note["caller"] or terms[j]["name"] != note["callee"]:
            raise ValueError("Wrong application declarations")
        (call,) = [
            c for c in report["results"][i]["call_types"] if c["route"] == step["route"] and c["target"] == j
        ]
        (pair,) = [p for p in call["arguments"] if p["path"] == note["argument"]]

        def packet(k):
            return verify_packet(root / f"terms/{k}.gz", terms[k], terms)

        rows = arguments(packet(i), packet(j), step["route"], report["results"][j]["inputs"])["rows"]
        if pair["expected"] != note["expected"] or not any(
            r["argument"] == pair["path"] and r.get("role") == "hypothesis" for r in rows
        ):
            raise ValueError("Wrong applied hypothesis")
