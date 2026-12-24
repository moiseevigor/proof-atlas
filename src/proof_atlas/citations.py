"""Compare directed manuscript citations with indexed constant occurrences."""

from collections import Counter, deque
import json
from pathlib import Path

from .project import validate, verify_packet
from .tracing import check_graph


def shortest(terms, origins, targets):
    """One shortest positive-length chain between distinct endpoint declarations."""
    # A shared root may visit an intermediate node before another root
    # reaches it, hiding a valid path back to the shared declaration.
    if len(origins) > 1 and not set(origins).isdisjoint(targets):
        paths = (shortest(terms, [i], targets) for i in dict.fromkeys(origins))
        return min(filter(None, paths), key=len, default=[])
    queue = deque(dict.fromkeys(origins))
    parent = dict.fromkeys(queue)
    while queue:
        i = queue.popleft()
        for j in sorted(map(int, terms[i]["links"]["value"])):
            if i != j and j in targets and (j not in parent or parent[i] is None):
                path = [j, i]
                while parent[path[-1]] is not None:
                    path.append(parent[path[-1]])
                return path[::-1]
            if j not in parent:
                parent[j] = i
                queue.append(j)
    return []


def compare(terms, origins, targets):
    shared = sorted(set(origins).intersection(targets))
    path = shortest(terms, origins, set(targets))
    steps = [
        dict(origin=i, target=j, route="value" + terms[i]["links"]["value"][str(j)])
        for i, j in zip(path, path[1:])
    ]
    types = [
        dict(origin=i, target=j, route="type" + suffix)
        for i in dict.fromkeys(origins)
        for j, suffix in sorted(((int(k), v) for k, v in terms[i]["links"]["type"].items()))
        if i != j and j in targets
    ]
    if not origins or not targets:
        status = "unlinked"
    elif steps:
        status = "direct" if len(steps) == 1 else "indirect"
    elif shared:
        status = "shared"
    elif types:
        status = "statement"
    else:
        status = "absent"
    return dict(status=status, proof=steps, statements=types, shared=shared)


def constants(packet, root):
    seen = set()
    todo = [packet[root]]
    while todo:
        node = todo.pop()
        if node in seen:
            continue
        seen.add(node)
        if packet["kind"][node] == 4:
            yield packet["payloads"][node]["name"]
        todo.extend(packet["children"][node])


def continuation(terms, origins, middle, targets):
    """Match both citation legs at the same indexed declaration."""
    first = compare(terms, origins, middle)
    second = compare(terms, middle, targets)
    incoming, outgoing = {}, {}
    for i in sorted(set(middle)):
        if first["proof"]:
            steps = compare(terms, origins, [i])["proof"]
            if steps:
                incoming[i] = steps
        if second["proof"]:
            steps = compare(terms, [i], targets)["proof"]
            if steps:
                outgoing[i] = steps
    common = sorted(incoming.keys() & outgoing.keys())
    left, right = first["proof"], second["proof"]
    if not origins or not middle or not targets:
        status = "unlinked"
    elif not left or not right:
        status = "gap"
    elif not common:
        status = "split"
    else:
        status = "joined" if left[-1]["target"] == right[0]["origin"] else "alternate"
        pivot = min(common, key=lambda i: (len(incoming[i]) + len(outgoing[i]), i))
        left, right = incoming[pivot], outgoing[pivot]
    return dict(
        status=status,
        legs=[first["status"], second["status"]],
        incoming=list(incoming),
        outgoing=list(outgoing),
        common=common,
        left=left,
        right=right,
    )


def chain_inventory(terms, books):
    chains = []
    for b, book in enumerate(books):
        items = book["claims"] + book["passages"]
        for i, origin in enumerate(items):
            for j in sorted(map(int, origin.get("cites", {}))):
                for k in sorted(map(int, items[j].get("cites", {}))):
                    chains.append(
                        dict(
                            book=b,
                            origin=i,
                            middle=j,
                            target=k,
                            repeated=len({i, j, k}) < 3,
                            **continuation(terms, origin["ids"], items[j]["ids"], items[k]["ids"]),
                        )
                    )
    return dict(counts=dict(Counter(row["status"] for row in chains)), paths=chains)


def audit(
    project,
    *,
    arguments=False,
    chains=False,
    objects=(),
    lean="lean",
    site=None,
    check_joins=False,
    import_paths=(),
):
    if check_joins and not objects:
        raise ValueError("--check-joins requires --chains and --objects")
    if import_paths and not check_joins:
        raise ValueError("Use --import-path with --check-joins")
    if (objects and not chains) or (site and not objects):
        raise ValueError("Use --chains and --objects for helper scans and optional --site")
    project = Path(project)
    rows = validate(project)
    terms = json.loads((project / "atlas.json").read_bytes())
    books = json.loads((project / "books.json").read_bytes())
    index = {t["name"]: i for i, t in enumerate(terms)}
    if len(index) != len(terms):
        raise ValueError("Ambiguous declaration names in citation audit")
    archived = []
    missing = []
    for i, term in enumerate(terms):
        packet = verify_packet(project / f"terms/{i}.gz", term, terms)
        check_graph(packet)
        for side in ("value", "type"):
            if any(str(int(k)) != k for k in term["links"][side]):
                raise ValueError("Noncanonical declaration index")
            names = set(constants(packet, side))
            if objects and side == "value":
                archived.append(names)
            found = {index[name] for name in names if name in index}
            listed = set(map(int, term["links"][side]))
            missing.extend(dict(origin=i, target=j, root=side) for j in sorted(found - listed))
    edges = []
    for b, book in enumerate(books):
        items = book["claims"] + book["passages"]
        for i, item in enumerate(items):
            for key, line in item.get("cites", {}).items():
                j = int(key)
                edges.append(
                    dict(
                        book=b, origin=i, target=j, line=line, **compare(terms, item["ids"], items[j]["ids"])
                    )
                )
    report = dict(
        scope="Directed citations and listed Lean references. Occurrences do not establish semantic support.",
        indexes={r["path"]: r["sha256"] for r in rows if r["path"] in ("books.json", "atlas.json")},
        declarations=len(terms),
        unlisted=missing,
        counts=dict(Counter(e["status"] for e in edges)),
        citations=edges,
    )
    if (project / "annotations.json").is_file():
        from .local_modules import module_report

        report["source_modules"] = module_report(project, terms)
    if chains:
        report["chains"] = chain_inventory(terms, books)
    if objects:
        from .helper_chains import supplement

        if missing:
            raise ValueError("Resolve missing indexed references before scanning helpers")
        report["helper_chains"] = supplement(
            project, terms, books, report, archived, objects, lean, site, check_joins, import_paths
        )
    if arguments:
        from .calls import call_inventory

        report["calls"] = call_inventory(project, terms, edges)
    return report
