"""Carry an unsigned replay with project data without changing the replayed identity."""

import json
from pathlib import Path

from .contract import CONFIG, MAX_INDEX
from .replay import canonical, checked_report, check_metadata, sha

FIELD = "replayEvidence"


def base_manifest(rows, original):
    """Discard host metadata, restore the original settings digest and match validate's order."""
    return [
        dict(path=row["path"], sha256=sha(original) if row["path"] == CONFIG else row["sha256"])
        for row in sorted(rows, key=lambda r: Path(r["path"]).parts)
    ]


def unpack(config, rows):
    """Recover the exact original bytes including whitespace. Never nest attachments."""
    evidence = config[FIELD]
    original = evidence["original"].encode()
    if "chainEvidence" in config:
        from .chain_attachment import original_rows

        rows, original = original_rows(config, rows)
        config = {k: v for k, v in config.items() if k != "chainEvidence"}
    base = json.loads(original)
    if FIELD in base or canonical(base) != canonical({k: v for k, v in config.items() if k not in (FIELD, "occurrenceEvidence")}):
        raise ValueError("Replay attachment belongs to different settings")
    raw = evidence["report"].encode()
    index = next(row["sha256"] for row in rows if row["path"] == "atlas.json")
    if evidence["index"] != index or sha(raw) != evidence["sha256"]:
        raise ValueError("Replay attachment digest or index mismatch")
    from .reading_guides import attached_guide

    attached_guide(evidence)
    return base_manifest(rows, original), original, json.loads(raw)


def check_attachment(config, rows, terms):
    """Host intake reads only the four indexes. Never consult a project path here."""
    try:
        base, _, report = unpack(config, rows)
        check_metadata(terms, config, base, report)
        for i, (term, row) in enumerate(zip(terms, report["results"], strict=True)):
            key = "archived_object" if report["mode"] == "source" else "object"
            if (
                type(row["index"]) is not int
                or row["index"] != i
                or row["name"] != term["name"]
                or row["packet"] != term["sha"]
                or row[key] != term["hash"]
            ):
                raise ValueError("Replay attachment has a mismatched declaration")
    except (AttributeError, KeyError, TypeError, IndexError, RecursionError) as error:
        raise ValueError("Malformed replay attachment") from error


def attach(root, rows, report_file, guide_file=None):
    from .reading_guides import attached_guide, check_guide

    raw = (root / CONFIG).read_bytes()
    if sha(raw) != next(row["sha256"] for row in rows if row["path"] == CONFIG):
        raise ValueError("Settings changed while packing")
    config = json.loads(raw)
    guide = report = None
    if FIELD in config:
        rows, raw, report = unpack(config, rows)
        guide = attached_guide(config[FIELD])
        del config[FIELD]
    elif "chainEvidence" in config:
        from .chain_attachment import original_rows

        rows, raw = original_rows(config, rows)
        del config["chainEvidence"]["original"]
    elif "occurrenceEvidence" in config:
        raw = config["occurrenceEvidence"].pop("original").encode()
        rows = base_manifest(rows, raw)
    if report_file is not None:
        report = checked_report(root, rows, json.loads(Path(report_file).read_bytes()))
    if report is None:
        raise ValueError("Supply the classified replay with --report")
    if guide_file is not None:
        guide = json.loads(Path(guide_file).read_bytes())
        if guide is None:
            raise ValueError("Missing guide")
    data = canonical(report)
    config[FIELD] = dict(
        original=raw.decode(),
        index=next(row["sha256"] for row in rows if row["path"] == "atlas.json"),
        sha256=sha(data),
        report=data.decode(),
    )
    if guide is not None:
        check_guide(root, config, report, guide)
        payload = canonical(guide)
        config[FIELD].update(guide=payload.decode(), guide_sha256=sha(payload))
    encoded = canonical(config)
    if len(encoded) > MAX_INDEX:
        raise ValueError("Attached report exceeds the configuration size limit")
    return encoded
