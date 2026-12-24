"""Recover the arguments immediately enclosing one saved proof reference."""

from functools import lru_cache
import json

from .project import verify_packet
from .tracing import PORTS


def outer_references(packet, node, path, scope):
    """Count outer variables in an expression, keeping the first occurrence of each.

    Levels are relative to each subexpression. Only crossing a body binds level
    zero and decreases the remaining levels. Shared children count at each port.
    """
    uses = {}
    pending = [node]
    while pending:
        i = pending.pop()
        if i in uses:
            continue
        kind = packet["kind"][i]
        children = packet["children"][i]
        if len(children) != len(PORTS[kind]) or any(not 0 <= c < i for c in children):
            raise ValueError("Invalid argument graph")
        missing = [c for c in children if c not in uses]
        if missing:
            pending.append(i)
            pending.extend(missing)
            continue
        found = {}
        if kind == 0:
            level = packet["payloads"][i]["index"]
            if type(level) is not int or level < 0:
                raise ValueError("Invalid variable index")
            found[level] = (1, "")
        for port, child in zip(PORTS[kind], children, strict=True):
            for level, (count, suffix) in uses[child].items():
                outer = level - (port == "body")
                if outer < 0:
                    continue
                if outer in found:
                    previous, first = found[outer]
                    found[outer] = (previous + count, first)
                else:
                    found[outer] = (count, "/" + port + suffix)
        uses[i] = found

    result = []
    for level, (count, suffix) in uses[node].items():
        if level >= len(scope):
            raise ValueError("Argument outside the caller scope")
        result.append(dict(binder=scope[-1 - level], first=path + suffix, count=str(count)))
    return result


def arguments(caller, callee, route, roles=(), *, direct_only=False):
    root, *ports = route.split("/")
    if root != "value":
        raise ValueError("Expected a proof reference")
    node = caller[root]
    path = root
    scope = []
    supplied = []
    definitions = {}
    for port in ports:
        kind = caller["kind"][node]
        children = caller["children"][node]
        if port == "fn":
            supplied.append((path + "/arg", children[1]))
        else:
            supplied.clear()
        if port == "body":
            if kind == 8:
                definitions[path] = (len(scope), children[1])
            scope.append(path)
        node = children[PORTS[kind].index(port)]
        path += "/" + port
    if caller["kind"][node] != 4 or caller["payloads"][node]["name"] != callee["name"]:
        raise ValueError("Wrong called declaration")
    reported = {r["route"]: r for r in roles if not r["branch"]}
    rows = []
    domain = "type"
    binder = callee["type"]
    while True:
        kind = callee["kind"][binder]
        if kind in (8, 10):
            domain += "/body" if kind == 8 else "/expr"
            binder = callee["children"][binder][-1]
            continue
        if kind != 7 or not supplied:
            break
        argument, value = supplied.pop()
        local = None
        if caller["kind"][value] == 0:
            level = caller["payloads"][value]["index"]
            if type(level) is not int or not 0 <= level < len(scope):
                raise ValueError("Argument outside the caller scope")
            local = scope[-1 - level]
        route_type = domain + "/domain"
        name = callee["payloads"][binder]["binderName"]
        row = dict(name=name, domain=route_type, argument=argument, binder=local)
        if local is None and not direct_only:
            row["references"] = outer_references(caller, value, argument, scope)
        if route_type in reported:
            r = reported[route_type]
            if r["name"] != name:
                raise ValueError("Wrong reported binder")
            row["role"] = "instance" if r["instance"] else "hypothesis" if r["proposition"] else "parameter"
            row["display"] = r["display"]
            if r.get("locals"):
                row["locals"] = r["locals"]
        rows.append(row)
        binder = callee["children"][binder][1]
        domain += "/body"
    if direct_only:
        return dict(rows=[r for r in rows if r["binder"] is not None])
    # Only follow referenced lets. The definition value precedes its own binder.
    reached = {}
    pending = [row["binder"] for row in rows if row["binder"]]
    pending.extend(ref["binder"] for row in rows for ref in row.get("references", []))
    for path in pending:
        if path not in definitions or path in reached:
            continue
        depth, value = definitions[path]
        refs = outer_references(caller, value, path + "/value", scope[:depth])
        reached[path] = refs
        pending.extend(ref["binder"] for ref in refs)
    return dict(
        rows=rows, remaining=kind == 7, trailing=[p for p, _ in reversed(supplied)], definitions=reached
    )


def call_inventory(project, terms, edges):
    @lru_cache(maxsize=12)
    def packet(i):
        return verify_packet(project / f"terms/{i}.gz", terms[i], terms)

    config = json.loads((project / "atlas.config.json").read_bytes())
    # audit() has already validated attached report identity and every input row.
    report = json.loads(config["replayEvidence"]["report"]) if "replayEvidence" in config else {}
    records = report.get("results", []) if report.get("classifier_sha256") else []
    calls = []
    seen = set()
    for edge in edges:
        for step in edge["proof"]:
            i, j, path = step["origin"], step["target"], step["route"]
            if (i, path) in seen:
                continue
            seen.add((i, path))
            roles = records[j]["inputs"] if records else []
            calls.append(dict(**step, **arguments(packet(i), packet(j), path, roles)))
    return calls
