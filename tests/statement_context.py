"""Opt-in structural audit of the supplied ProofAtlas/2 projects."""

import json
from pathlib import Path
import sys
from collections import Counter

from proof_atlas.context import logical_context
from proof_atlas.project import verify_packet
from proof_atlas.tracing import check_graph


def audit(root):
    terms = json.loads((root / "atlas.json").read_bytes())
    stats = Counter()
    for i, term in enumerate(terms):
        packet = verify_packet(root / f"terms/{i}.gz", term, terms)
        check_graph(packet)
        route = "type"
        node = packet["type"]
        while packet["kind"][node] == 7:
            route += "/body"
            node = packet["children"][node][1]
        answer = logical_context(packet, route)
        if answer["node"] != node:
            raise ValueError(f"{i}: wrong statement body")
        stats["explicit_binders"] += bool(answer["frames"])
        stats["statements"] += 1
        for ident, path in term["links"]["type"].items():
            entry = logical_context(packet, "type" + path)
            if packet["payloads"][entry["node"]]["name"] != terms[int(ident)]["name"]:
                raise ValueError(f"{i}: wrong statement reference")
            stats["references"] += 1
            stats["unclassified"] += any(x["kind"] == "opaque" for x in entry["frames"])
            print(term["name"], "→", terms[int(ident)]["name"], [x["label"] for x in entry["frames"]])
    print(root, dict(stats))


if __name__ == "__main__":
    for directory in sys.argv[1:]:
        audit(Path(directory))
