"""Reconstruct reachable sets from packet bodies without consulting atlas links."""

from collections import Counter
import gzip
import json
from pathlib import Path
import sys


def check(site):
    root = Path(site)
    terms = json.loads((root / "atlas.json").read_bytes())
    books = json.loads((root / "books.json").read_bytes())
    paths = json.loads(root.with_suffix(".json").read_bytes())["chains"]["paths"]
    index = {t["name"]: i for i, t in enumerate(terms)}
    graph = []
    for i, term in enumerate(terms):
        packet = json.loads(gzip.decompress((root / f"terms/{i}.gz").read_bytes()))
        assert term["name"] == packet["name"]
        nodes = {packet["value"]}
        seen = set()
        reach = set()
        while nodes:
            n = nodes.pop()
            seen.add(n)
            if packet["kind"][n] == 4:
                name = packet["payloads"][n]["name"]
                if name in index:
                    reach.add(index[name])
            nodes.update(set(packet["children"][n]) - seen)
        graph.append(reach)
    # Layered closure from each single declaration, ignoring zero-length self matches.
    distances = {}

    def distance(i, j):
        if i not in distances:
            known = {i: 0}
            front = {i}
            depth = 0
            while front:
                front = set().union(*(graph[x] for x in front)) - known.keys()
                depth += 1
                known.update(dict.fromkeys(front, depth))
            del known[i]
            distances[i] = known
        return distances[i].get(j)

    expected = set()
    for b, book in enumerate(books):
        items = book["claims"] + book["passages"]
        expected.update(
            (b, i, int(j), int(k))
            for i, item in enumerate(items)
            for j in item.get("cites", {})
            for k in items[int(j)].get("cites", {})
        )
    for row in paths:
        b, i, j, k = (row[x] for x in ("book", "origin", "middle", "target"))
        expected.remove((b, i, j, k))
        items = books[b]["claims"] + books[b]["passages"]
        a, m, z = (items[n]["ids"] for n in (i, j, k))
        left = {x: min(filter(None, (distance(u, x) for u in a)), default=None) for x in m}
        right = {x: min(filter(None, (distance(x, v) for v in z)), default=None) for x in m}
        assert row["incoming"] == sorted(x for x in m if left[x])
        assert row["outgoing"] == sorted(x for x in m if right[x])
        common = sorted(x for x in m if left[x] and right[x])
        assert row["common"] == common
        if common:
            length, pivot = min((left[x] + right[x], x) for x in common)
            assert row["left"][-1]["target"] == row["right"][0]["origin"] == pivot
            assert len(row["left"]) + len(row["right"]) == length
        for steps, source, target in [(row["left"], a, m), (row["right"], m, z)]:
            if steps:
                assert steps[0]["origin"] in source and steps[-1]["target"] in target
                assert steps[0]["origin"] != steps[-1]["target"]
                assert all(x["target"] in graph[x["origin"]] for x in steps)
                assert all(x["target"] == y["origin"] for x, y in zip(steps, steps[1:]))
    assert not expected
    print(site, len(graph), len(paths), Counter(x["status"] for x in paths if not x["repeated"]), flush=True)


if __name__ == "__main__":
    for site in sys.argv[1:]:
        check(site)
