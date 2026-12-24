"""Portable unsigned reference paths, kept separate from the indexed replay."""

import json

from . import path_guides
from .contract import CONFIG, MAX_INDEX
from .replay import canonical, sha

FIELD = "chainEvidence"


def embed(site, result):
    raw = (site / CONFIG).read_bytes()
    config = json.loads(raw)
    if FIELD in config:
        raise ValueError("Scan the original edition without an existing helper scan")
    report = canonical(result)
    packets = {}
    for i in result["helpers"]:
        path = f"terms/helper-{i}.gz"
        packets[path] = sha((site / path).read_bytes())
    config[FIELD] = dict(report=report.decode(), sha256=sha(report), packets=packets)
    if "replayEvidence" not in config:
        config[FIELD]["original"] = config.get("occurrenceEvidence", {}).pop("original", raw.decode())
    data = canonical(config)
    if len(data) > MAX_INDEX:
        raise ValueError("Helper scan exceeds the configuration size limit")
    (site / CONFIG).write_bytes(data)


def original_rows(config, rows):
    """Restore only the original settings and omit exactly the validated extra packets."""
    from .attachment import base_manifest

    attachment = config[FIELD]
    original = (config["replayEvidence"] if "replayEvidence" in config else attachment)["original"].encode()
    base = {k: v for k, v in config.items() if k not in (FIELD, "replayEvidence", "occurrenceEvidence")}
    if canonical(json.loads(original)) != canonical(base):
        raise ValueError("Helper scan belongs to different settings")
    return base_manifest([r for r in rows if r["path"] not in attachment["packets"]], original), original


def check_attachment(config, rows, terms, books):
    """Host intake binds the report and compressed files without opening proof packets."""
    try:
        value = config[FIELD]
        raw = value["report"].encode()
        report = json.loads(raw)
        files = {r["path"]: r["sha256"] for r in rows}
        if (
            sha(raw) != value["sha256"]
            or report["indexes"] != {p: files[p] for p in ("atlas.json", "books.json")}
            or canonical(report["indexed"]) != canonical(len(terms))
            or report["modules"] != {t["module"]: t["hash"] for t in terms}
        ):
            raise ValueError("Helper scan digest or edition mismatch")
        expected = {}
        nodes = dict(enumerate(terms))
        names = {t["name"] for t in terms}
        for key, t in report["helpers"].items():
            i = int(key)
            if (
                str(i) != key
                or not len(terms) <= i < report["theorems"]
                or t["name"] in names
                or t["module"] not in report["modules"]
            ):
                raise ValueError("Invalid helper declaration")
            names.add(t["name"])
            nodes[i] = t
            path = f"terms/helper-{i}.gz"
            expected[path] = files[path]
        if expected != value["packets"]:
            raise ValueError("Helper packet manifest mismatch")
        original_rows(config, rows)
        check_paths(report, nodes, terms, books)
        path_guides.checked(value, report, books)
    except (AttributeError, KeyError, TypeError, IndexError, RecursionError, OverflowError) as err:
        raise ValueError("Malformed helper scan") from err


def check_paths(report, nodes, terms, books):
    from .citations import continuation
    from .joint_paths import evidence

    unique = {}
    seen = set()
    used = set()
    for row in report["witnesses"]:
        key = tuple(row[k] for k in ("book", "origin", "middle", "target"))
        if any(type(i) is not int or i < 0 for i in key) or key in seen:
            raise ValueError("Invalid manuscript path")
        seen.add(key)
        b, i, j, k = key
        items = books[b]["claims"] + books[b]["passages"]
        if str(j) not in items[i]["cites"] or str(k) not in items[j]["cites"]:
            raise ValueError("Missing manuscript citation")
        first, middle, last = (items[x]["ids"] for x in (i, j, k))
        old = continuation(terms, first, middle, last)
        left, right = row["left"], row["right"]
        pivot = left[-1]["target"]
        if (
            old["common"]
            or old["status"] != row["previous"]
            or left[0]["origin"] not in first
            or pivot != right[0]["origin"]
            or pivot not in middle
            or pivot not in row["common"]
            or right[-1]["target"] not in last
        ):
            raise ValueError("Mismatched citation endpoints")
        current = left[0]["origin"]
        helpers = set()
        for step in left + right:
            a, b, path = step["origin"], step["target"], step["route"]
            if (
                any(type(x) is not int or x not in nodes for x in (a, b))
                or a != current
                or not (path == "value" or path.startswith("value/"))
            ):
                raise ValueError("Disconnected proof reference")
            if b >= len(terms):
                helpers.add(b)
            current = b
            unique[a, b, path] = step
        if not helpers:
            raise ValueError("Expected an additional theorem")
        used.update(helpers)
    if used != set(nodes) - set(range(len(terms))):
        raise ValueError("Unreferenced helper packet")
    if "joint" in report:
        joint = report["joint"]
        ids = sorted({x for a, b, _ in unique for x in (a, b)})
        checked = evidence(nodes, unique.values(), [joint["theorems"][str(i)] for i in ids], joint["calls"])
        if not ids or canonical(checked) != canonical(joint):
            raise ValueError("Joint import evidence differs from proof paths")


def check_packets(root, config, terms, books):
    from .project import constant_at
    from .replay import packet
    from .tracing import check_graph

    report = json.loads(config[FIELD]["report"])
    path_guides.checked(config[FIELD], report, books, root)
    nodes = dict(enumerate(terms))
    nodes.update({int(i): t for i, t in report["helpers"].items()})
    loaded = {}
    try:
        for row in report["witnesses"]:
            for step in row["left"] + row["right"]:
                i = step["origin"]
                if i not in loaded:
                    data = packet(root, i if i < len(terms) else f"helper-{i}", nodes[i])
                    check_graph(data)
                    if data["name"] != nodes[i]["name"]:
                        raise ValueError("Wrong helper packet")
                    loaded[i] = data
                if constant_at(loaded[i], step["route"]) != nodes[step["target"]]["name"]:
                    raise ValueError("Wrong cited theorem")
    except (AttributeError, KeyError, IndexError, TypeError, ValueError, RecursionError) as err:
        raise ValueError("Invalid helper proof occurrence") from err
