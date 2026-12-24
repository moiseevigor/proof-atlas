"""Portable, unsigned Lean judgments. Host checks indexes, local checks also walk packets."""

import json
from pathlib import Path
import re

from .contract import CONFIG, MAX_INDEX
from .replay import canonical, sha

FIELD = "occurrenceEvidence"


def verify(config, rows, terms, root=None):
    from .occurrence_types import checked, script, source_inputs, verify_packet, check_graph

    try:
        evidence = config[FIELD]
        if "replayEvidence" not in config and "chainEvidence" not in config:
            if canonical(json.loads(evidence["original"])) != canonical(
                {k: v for k, v in config.items() if k != FIELD}
            ):
                raise ValueError("Occurrence settings mismatch")
        elif "original" in evidence:
            raise ValueError("Duplicate original settings")
        raw = evidence["reports"].encode()
        index = next(row["sha256"] for row in rows if row["path"] == "atlas.json")
        if evidence["index"] != index or evidence["sha256"] != sha(raw):
            raise ValueError("Occurrence index or digest mismatch")
        reports = json.loads(raw)
        if not isinstance(reports, list) or not reports:
            raise ValueError("Missing occurrence reports")
        by_name = {term["name"]: i for i, term in enumerate(terms)}
        seen = set()
        sources = None
        packets = {}
        for report in reports:
            i = by_name[report["name"]]
            term = terms[i]
            module = term["module"]
            modules = report["modules"]
            identical = modules[module]["object"] == term["hash"]
            if (
                report["packet"] != term["sha"]
                or report["module"] != module
                or report["checker"] != sha(script(module).encode())
                or report["object_identical"] is not identical
                or config.get("lean") != "4.33.1"
                or not re.fullmatch(r"Lean \(version 4\.33\.1, [A-Za-z0-9._, +()-]+\)", report["lean"])
            ):
                raise ValueError("Occurrence provenance mismatch")
            if report["mode"] == "objects":
                if not identical or modules != {module: dict(object=term["hash"])}:
                    raise ValueError("Occurrence object mismatch")
            elif report["mode"] == "source":
                for item in modules.values():
                    if not all(re.fullmatch("[a-f0-9]{64}", item[k]) for k in ("source", "object")):
                        raise ValueError("Invalid occurrence module hashes")
                if root is not None:
                    if sources is None:
                        sources, graph = source_inputs(root, terms)
                    if set(modules) != graph[module] or any(
                        sha(sources[m].encode()) != item["source"] for m, item in modules.items()
                    ):
                        raise ValueError("Occurrence source mismatch")
            else:
                raise ValueError("Unknown occurrence mode")
            positions = report["positions"]
            if not isinstance(positions, list) or not positions:
                raise ValueError("No saved positions")
            for row in positions:
                key = (i, row["route"])
                if key in seen or type(row["node"]) is not int or not isinstance(row["route"], str):
                    raise ValueError("Duplicate or invalid occurrence")
                seen.add(key)
            if root is not None:
                if i not in packets:
                    packets[i] = verify_packet(root / f"terms/{i}.gz", term, terms)
                    check_graph(packets[i])
                resolved = checked(packets[i], [r["route"] for r in positions], [r.copy() for r in positions])
                if resolved != positions:
                    raise ValueError("Occurrence node mismatch")
        return reports
    except (AttributeError, KeyError, IndexError, TypeError, RecursionError) as error:
        raise ValueError("Malformed occurrence evidence") from error


def attach_judgments(root, rows, settings, paths):
    raw = (root / CONFIG).read_bytes() if settings is None else settings
    config = json.loads(raw)
    terms = json.loads((root / "atlas.json").read_bytes())
    reports = verify(config, rows, terms, root) if FIELD in config else []
    for path in paths:
        result = json.loads(Path(path).read_bytes())
        if not isinstance(result, dict) or "kernel" not in result:
            raise ValueError("Use inspect with --compile or --objects to save kernel judgments")
        reports.append(result["kernel"])
    data = canonical(reports)
    evidence = config.setdefault(FIELD, {})
    if "chainEvidence" not in config and "replayEvidence" not in config:
        evidence.setdefault("original", raw.decode())
    evidence.update(index=sha((root / "atlas.json").read_bytes()), reports=data.decode(), sha256=sha(data))
    encoded = canonical(config)
    if len(encoded) > MAX_INDEX:
        raise ValueError("Occurrence evidence exceeds the configuration size limit")
    verify(config, rows, terms, root)
    return encoded
