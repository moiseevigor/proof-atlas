"""Two-pass variable resolution from a pinned proof packet, without source labels."""

import json
from pathlib import Path

from .bindings import binding
from .project import verify_packet
from .tracing import PORTS, check_graph


def card(packet, route):
    selected = binding(packet, route)
    root, *steps = route.split("/")
    node = packet[root]
    path = root
    candidates = []
    for field in steps:
        kind = packet["kind"][node]
        info = packet["payloads"][node]
        if kind in (6, 7, 8):
            name = info["declName"] if kind == 8 else info["binderName"]
            candidates.append(dict(path=path, field=field, name=name, kind={6: "λ", 7: "∀", 8: "let"}[kind]))
        node = packet["children"][node][PORTS[kind].index(field)]
        path += "/" + field
    return dict(route=route, node=node, index=selected["index"], candidates=candidates)


def resolve(item):
    active = [c for c in item["candidates"] if c["field"] == "body"]
    return active[-1 - item["index"]]


def prepare(project, plan, mode):
    from .study import digest, render, require

    require(mode in ("flat", "nested"), "Use flat or nested for the binding study")
    root = Path(project)
    spec = plan["binding"]
    index = spec["index"]
    terms = json.loads((root / "atlas.json").read_bytes())
    require(type(index) is int and 0 <= index < len(terms), "Unknown declaration")
    term = terms[index]
    require(term["name"] == spec["name"] and term["sha"] == spec["sha"], "Changed binding study edition")
    packet = verify_packet(root / f"terms/{index}.gz", term, terms)
    check_graph(packet)
    pairs = []
    seen = set()
    for task in plan["tasks"]:
        routes = task["routes"]
        require(
            isinstance(routes, list)
            and len(routes) == 2
            and all(isinstance(r, str) for r in routes)
            and len(set(routes)) == 2
            and frozenset(routes) not in seen,
            "Expected a distinct pair of positions",
        )
        seen.add(frozenset(routes))
        pair = [card(packet, r) for r in routes]
        owners = [binding(packet, r)["binder"] for r in routes]
        require([resolve(item)["path"] for item in pair] == owners, "Inconsistent lexical context")
        expected = "supported" if owners[0] == owners[1] else "unsupported"
        require(task["expected"] == expected, "Examiner verdict disagrees with packet")
        pairs.append(pair)
    require(pairs, "Missing scope questions")
    data = dict(
        mode=mode,
        title=plan["title"],
        context=plan["context"],
        binding=dict(index=index, name=term["name"], sha=term["sha"]),
        pairs=pairs,
        lean=packet["lean"],
    )
    data["study"] = digest([render(data), plan])
    return data


def score_pass(pair, answer, expected):
    from .study import VERDICTS, require

    require(isinstance(answer, dict) and answer.get("verdict") in VERDICTS, "Missing binding judgment")
    picks = answer.get("entries")
    require(isinstance(picks, list) and len(picks) == 2, "Cite both positions")
    matches = []
    for item, pick in zip(pair, picks, strict=True):
        choices = [c["path"] + "/" + c["field"] for c in item["candidates"]]
        require(pick == "?" or pick in choices, "Unknown binder path")
        matches.append(None if pick == "?" else pick == resolve(item)["path"] + "/body")
    verdict = answer["verdict"]
    correct = verdict == expected
    return dict(
        verdict=verdict,
        correct=correct,
        entries=picks,
        matches=matches,
        localized=all(matches),
        resolved=correct and all(matches),
        false_acceptance=verdict == "supported" if expected == "unsupported" else None,
    )


def score(data, plan, answers):
    from .study import digest, require

    results = []
    for i, (pair, task, answer) in enumerate(zip(data["pairs"], plan["tasks"], answers, strict=True), 1):
        require(
            isinstance(answer, dict) and answer.get("routes") == task["routes"], "Changed binding question"
        )
        first = score_pass(pair, answer.get("initial"), task["expected"])
        final = score_pass(pair, answer.get("final"), task["expected"])
        reason = answer.get("explanation")
        require(isinstance(reason, str) and reason.strip(), "Explain the binding decisions")
        owners = [resolve(item) for item in pair]
        key = " ".join(
            f"{letter} at {item['route']} uses #{item['index']} to reach {owner['kind']} {owner['name']} at {owner['path']}/body."
            for letter, item, owner in zip("AB", pair, owners, strict=True)
        )
        results.append(
            dict(
                question=i,
                claim=f"{plan['title']} · Pair {i}. Both positions refer to the same binder.",
                initial=first,
                **final,
                explanation=reason,
                explanation_credit=None,
                rubric=key
                + " Count enclosing bodies from the inside. Explain the effect of the intervening fields. Distinguish lexical identity from mathematical equality.",
            )
        )
    return dict(
        study=data["study"], mode=data["mode"], binding=data["binding"], key=digest(plan), results=results
    )


def counts(rows):
    initial = [r["initial"] for r in rows]
    return dict(
        initial_correct=sum(r["correct"] for r in initial),
        initial_localized=sum(r["localized"] for r in initial),
        initial_false_acceptance=sum(r["false_acceptance"] is True for r in initial),
        initial_resolved=sum(r["resolved"] for r in initial),
        final_resolved=sum(r["resolved"] for r in rows),
        gained=sum(not r["initial"]["resolved"] and r["resolved"] for r in rows),
        lost=sum(r["initial"]["resolved"] and not r["resolved"] for r in rows),
        initial_entries=sum(x is True for r in initial for x in r["matches"]),
        final_entries=sum(x is True for r in rows for x in r["matches"]),
    )


def change(reader, total):
    """Bound the net number resolved on pass two without filling missing returns."""
    if "bindings" not in reader:
        return dict(primary=None, lower=-total, upper=total)
    row = reader["bindings"]
    net = row["gained"] - row["lost"]
    return dict(primary=net, lower=net, upper=net)
