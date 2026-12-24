"""Describe the logical surroundings of one occurrence in an exported Lean type."""

import json
from pathlib import Path

from .project import verify_packet
from .tracing import PORTS, check_graph


def application(packet, node):
    """Recover the constant and arguments of a curried application."""
    arguments = []
    while packet["kind"][node] == 5:
        node, argument = packet["children"][node]
        arguments.append(argument)
    if packet["kind"][node] != 4:
        return None, []
    return packet["payloads"][node]["name"], arguments[::-1]


def logical_context(packet, route):
    """Recognize only complete syntactic forms. An opaque step ends interpretation."""
    root, *steps = route.split("/")
    if root not in ("type", "value"):
        raise ValueError("Invalid route root")
    nodes = [packet[root]]
    for step in steps:
        node = nodes[-1]
        ports = PORTS[packet["kind"][node]]
        if step not in ports:
            raise ValueError(f"Missing port {step} at node {node}")
        nodes.append(packet["children"][node][ports.index(step)])
    result = dict(route=route, node=nodes[-1], frames=[])
    frames = result["frames"]
    i = 0

    def frame(kind, label):
        frames.append(dict(kind=kind, label=label, node=nodes[i], route="/".join([root, *steps[:i]])))

    if root == "value":
        frame("proof", "Proof term")
        return result
    while i < len(steps):
        node = nodes[i]
        kind = packet["kind"][node]
        if kind == 7:
            binder = packet["payloads"][node]
            name = binder["binderName"] or "_"
            if steps[i] == "domain":
                frame("domain", f"Input type · {name}")
            elif binder["binderInfo"] == "default":
                frame("forall", f"∀ {name}")
            i += 1
            continue
        if kind == 8:
            name = packet["payloads"][node]["declName"]
            frame("let", f"let {name} · {steps[i]}")
            i += 1
            continue
        if kind == 10:
            i += 1
            continue
        head, args = application(packet, node)
        if head in ("And.left", "And.right") and len(args) == 3 and steps[i] == "arg":
            frame("projection", "Take left conjunct" if head == "And.left" else "Take right conjunct")
            i += 1
            continue
        if head and args and steps[i:] == ["fn"] * len(args):
            frame(
                "application",
                "Applied to one argument" if len(args) == 1 else f"Applied to {len(args)} arguments",
            )
            break
        if head == "Not" and len(args) == 1 and steps[i] == "arg":
            frame("not", "¬ Negated")
            i += 1
            continue
        if (
            head == "Exists"
            and len(args) == 2
            and packet["kind"][args[1]] == 6
            and steps[i : i + 2] == ["arg", "body"]
        ):
            name = packet["payloads"][args[1]]["binderName"]
            frame("exists", f"∃ {name}")
            i += 2
            continue
        if head in ("And", "Or", "Iff") and len(args) == 2:
            symbol = {"And": "∧", "Or": "∨", "Iff": "↔"}[head]
            if steps[i] == "arg":
                frame(head.lower(), symbol + " Right")
                i += 1
                continue
            if steps[i : i + 2] == ["fn", "arg"]:
                frame(head.lower(), symbol + " Left")
                i += 2
                continue
        frame("opaque", "Further structure unclassified")
        break
    return result


def inspect_route(project, index, route, *, bindings=False):
    """Check the indexed packet before interpreting a supplied expression path."""
    root = Path(project)
    terms = json.loads((root / "atlas.json").read_bytes())
    if not 0 <= index < len(terms):
        raise ValueError("Unknown theorem index")
    term = terms[index]
    path = root / f"terms/{index}.gz"
    packet = verify_packet(path, term, terms)
    check_graph(packet)
    result = logical_context(packet, route)
    node = result["node"]
    if packet["kind"][node] == 4:
        result["constant"] = packet["payloads"][node]["name"]
    if bindings:
        from .bindings import contrasts

        result["bindings"] = contrasts(packet, route)
    return dict(name=term["name"], sha=term["sha"], **result)
