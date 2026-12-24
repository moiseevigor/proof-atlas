"""Follow local Lean definitions used by the cited statement, separately in each replay."""

from collections import deque
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from . import concrete_cases
from .citation_review import first_change, label, position
from .local_modules import dependencies, support_sources
from .replay import annotations, canonical, replay_sources, sha
from .tracing import check_graph, PORTS

HERE = Path(__file__).parent


def scan(work, modules, lean):
    (work / "definitions.txt").write_text("".join(f"objects/{m}.olean\n" for m in sorted(modules)))
    (work / "Export.lean").write_bytes((HERE / "Export.lean").read_bytes())
    subprocess.check_output([lean, "-o", "Export.olean", "Export.lean"], cwd=work, stderr=subprocess.STDOUT)
    raw = subprocess.check_output(
        [lean, HERE / "LocalDefinitions.lean"],
        cwd=work,
        env=dict(os.environ, LEAN_PATH=str(work)),
        stderr=subprocess.STDOUT,
    )
    catalog = {}
    for line in raw.splitlines():
        p = json.loads(line)
        check_graph(p)
        module = Path(p["file"]).stem
        if module not in modules or p["name"] in catalog:
            raise ValueError("Unexpected or ambiguous local definition")
        catalog[p["name"]] = p
    return catalog


def references(packet, roots):
    visited = set()
    todo = deque((packet[k], k) for k in roots)
    while todo:
        node, path = todo.popleft()
        if node in visited:
            continue
        visited.add(node)
        kind = packet["kind"][node]
        if kind == 4:
            yield packet["payloads"][node], path
        for child, port in zip(packet["children"][node], PORTS[kind], strict=True):
            todo.append((child, path + "/" + port))


def reachable(statement, catalog):
    routes = {}
    outside = set()
    todo = deque([(statement, ["type"], [])])
    while todo:
        packet, roots, chain = todo.popleft()
        for ref, path in references(packet, roots):
            name = ref["name"]
            if name not in catalog:
                outside.add(name)
                continue
            target = catalog[name]
            if target["nameParts"] != ref["nameParts"]:
                raise ValueError("Local constant name collision")
            if name in routes:
                continue
            routes[name] = chain + [dict(name=name, route=path)]
            todo.append((target, ["type", "value"], routes[name]))
    return routes, sorted(outside)


def replay(index, entry, lean, cases=()):
    root, terms = index.root, index.terms
    sources = {m: (root / "lean" / (m + ".lean")).read_text() for m in {t["module"] for t in terms}}
    support = support_sources(annotations(root) or {}, root / "lean")
    modules = dependencies(sources, support)[entry["module"]]
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        stage = work / "objects"
        results = replay_sources(root, terms, lean, work, stage=stage)
        objects = {m: sha((stage / (m + ".olean")).read_bytes()) for m in sorted(modules)}
        catalog = scan(work, modules, lean)
        routes, outside = reachable(index.packet(entry["index"]), catalog)
        checks = concrete_cases.check(work, stage, entry, routes, cases, lean) if cases else []
    records = {}
    for name, chain in routes.items():
        p = catalog[name]
        module = Path(p["file"]).stem
        records[name] = dict(
            module=module,
            chain=chain,
            object=objects[module],
            export=sha(canonical(p)),
            link=index.fragment(entry["book"], entry["claim"], entry["index"], chain[0]["route"]),
        )
    return (
        dict(
            records=records,
            external_or_other=outside,
            objects=objects,
            replayed=len(results),
            source_hashes={m: sha((root / "lean" / (m + ".lean")).read_bytes()) for m in sorted(modules)},
            object_mismatches=[r["name"] for r in results if not r["object_identical"]],
        ),
        catalog,
        checks,
    )


def changes(old, new):
    result = []
    for name in sorted(set(old) | set(new)):
        if name not in old or name not in new:
            result.append(dict(name=name, status="added" if name in new else "removed"))
            continue
        a, b = old[name], new[name]
        if a["nameParts"] != b["nameParts"]:
            raise ValueError("Distinct Lean names have the same display text")
        changes = {}
        if a["universes"] != b["universes"]:
            changes["universes"] = dict(labels=[a["universes"], b["universes"]])
        for root in ("type", "value"):
            path = first_change(a, b, a[root], b[root], root)
            if path:

                def payload(p):
                    return p["payloads"][position(p, path)[0]]

                changes[root] = dict(
                    route=path, labels=[label(a, path), label(b, path)], payloads=[payload(a), payload(b)]
                )
        result.append(dict(name=name, status="changed" if changes else "matched", differences=changes))
    return result


def compare_definitions(old, new, report, lean, inputs=()):
    if "differences" not in report:
        raise ValueError("Definition replay needs a linked declaration in both editions")
    cases = concrete_cases.parse_cases(inputs)
    a, x, left = replay(old, report["before"], lean, cases)
    b, y, right = replay(new, report["after"], lean, cases)
    result = dict(
        before=a,
        after=b,
        results=changes({k: x[k] for k in a["records"]}, {k: y[k] for k in b["records"]}),
        scope="Local Lean definitions reached from the statement, following their types and bodies. Other declaration kinds and external libraries are outside this comparison. Matching syntax does not establish semantic equivalence.",
    )

    if cases:
        result["cases"] = concrete_cases.combine(cases, left, right)
    return result


def panel(report, before=None, after=None):
    from html import escape

    rows = report["results"]
    changed = sum(r["status"] != "matched" for r in rows)
    out = concrete_cases.panel(report["cases"], before, after) if "cases" in report else ""
    out += f"<h2>Local definitions in the statement</h2><p>Replayed both source editions. {changed} of {len(rows)} reachable definitions differ or appear on one side only.</p>"
    out += f'<p>{escape(report["scope"])}</p>'
    if any(report[s]["object_mismatches"] for s in ("before", "after")):
        out += "<p>Some recompiled objects differ from the archived hashes. This comparison uses fresh objects. See the full comparison for details.</p>"
    for item in sorted(rows, key=lambda r: r["status"] == "matched"):
        name = item["name"]
        title = f'{escape(name)} · {escape(item["status"])}'
        detail = ""
        for key, diff in item.get("differences", {}).items():
            labels = " → ".join(escape(str(v)) for v in diff["labels"])
            detail += f'<p>{escape(key.capitalize())} at <code>{escape(diff.get("route","parameters"))}</code><br>{labels}</p>'
        links = ""
        for side, caption in (("before", "Original"), ("after", "Candidate")):
            data = report[side]["records"].get(name)
            if data:
                chain = " → ".join(escape(step["name"]) for step in data["chain"])
                links += f'<a href="{side}/{escape(data["link"])}">{caption} · {chain}</a>'
        body = f"{detail}<nav>{links}</nav>"
        if item["status"] == "matched":
            out += f"<details><summary>{title}</summary>{body}</details>"
        else:
            out += f"<section><strong>{title}</strong>{body}</section>"
    return out
