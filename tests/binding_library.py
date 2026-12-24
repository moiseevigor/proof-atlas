"""One reproducible variable probe per nonempty root of each archived declaration."""

from collections import Counter
import json
from pathlib import Path
import sys

from proof_atlas.bindings import contrasts
from proof_atlas.citation_review import position
from proof_atlas.project import verify_packet
from proof_atlas.tracing import PORTS, check_graph


def first_variable(packet, root):
    seen = set()
    todo = [(packet[root], root)]
    while todo:
        node, route = todo.pop()
        if node in seen:
            continue
        seen.add(node)
        kind = packet["kind"][node]
        if kind == 0:
            return route
        for port, child in reversed(list(zip(PORTS[kind], packet["children"][node], strict=True))):
            todo.append((child, route + "/" + port))


def audit(project):
    terms = json.loads((project / "atlas.json").read_bytes())
    counts = Counter()
    for i, term in enumerate(terms):
        packet = verify_packet(project / f"terms/{i}.gz", term, terms)
        check_graph(packet)
        counts["terms"] += 1
        for root in ("type", "value"):
            route = first_variable(packet, root)
            if route is None:
                continue
            counts[root] += 1
            cases = contrasts(packet, route)
            for key, entry in cases.items():
                if entry is None:
                    continue
                node, scope = position(packet, entry["route"])
                level = packet["payloads"][node]["index"]
                binder, owner = scope[-1-level]
                if (node, level, binder) != (entry["node"], entry["index"], entry["binder"]):
                    raise ValueError(f"{term['name']} · wrong resolution")
                if position(packet, entry["domain"])[0] != packet["children"][owner][0]:
                    raise ValueError(f"{term['name']} · wrong input type")
                selected = cases["selected"]
                if key == "same_node" and (node != selected["node"] or binder == selected["binder"]):
                    raise ValueError(f"{term['name']} · wrong shared node")
                if key == "same_binder" and (binder != selected["binder"] or level == selected["index"]):
                    raise ValueError(f"{term['name']} · wrong shared binder")
                counts[key] += 1
    print(project, dict(counts), flush=True)


if __name__ == "__main__":
    for directory in sys.argv[1:]:
        audit(Path(directory))
