"""Source positions established by comparing two Lean elaborations of a theorem."""

import re
from functools import cache

PORTS = [
    (),
    (),
    (),
    (),
    (),
    ("fn", "arg"),
    ("domain", "body"),
    ("domain", "body"),
    ("type", "value", "body"),
    (),  # Literal
    ("expr",),
    ("expr",),
]


def instrument(source, spans):
    """Wrap the selected terms once, preserving an optional named binder prefix."""
    if "atlasMark" in source or not spans:
        raise ValueError("Expected unmarked Lean source and at least one selection")
    edits = []
    definitions = []
    for i, span in enumerate(spans):
        if not span.strip() or source.count(span) != 1:
            raise ValueError("Missing or ambiguous source span")
        end = source.index(span) + len(span)
        term = re.sub(r"^\w+\s*:\s+(?!=)", "", span)
        definitions.append(f"abbrev atlasMark{i} {{α : Sort u}} (x : α) : α := x\n")
        edits.append((end - len(term), end, f"(atlasMark{i} ({term}))"))
    last = len(source)
    for begin, end, replacement in sorted(edits, reverse=True):
        if end > last:
            raise ValueError("Overlapping source spans")
        source = source[:begin] + replacement + source[end:]
        last = begin
    from .local_modules import header

    end, _ = header(source)
    return source[:end] + "".join(definitions) + source[end:]


def payload(packet, node):
    value = packet["payloads"][node]
    # Lean may renumber generated hygiene suffixes. Keep the binder mode and
    # every bound-variable index, including those pointing outside this node.
    if packet["kind"][node] in (6, 7) and "._hygCtx._hyg." in value["binderName"]:
        return {
            **value,
            "binderName": value["binderName"].rsplit(".", 1)[0],
            "binderNameParts": value["binderNameParts"][:-1],
        }
    return value


def check_graph(packet):
    kinds = packet["kind"]
    for i, (kind, children) in enumerate(zip(kinds, packet["children"], strict=True)):
        if type(kind) is not int or not 0 <= kind < len(PORTS) or len(children) != len(PORTS[kind]):
            raise ValueError("Invalid expression form")
        if any(type(n) is not int or not 0 <= n < i for n in children):
            raise ValueError("Expected a bottom-up expression graph")
    for root in ("type", "value"):
        if type(packet[root]) is not int or not 0 <= packet[root] < len(kinds):
            raise ValueError("Invalid expression root")


def source_routes(packet):
    """Reconstruct every marked occurrence after comparing both entire expression roots."""
    trace = packet["trace"]
    spans = trace["spans"]
    marked = trace["packet"]
    if marked["name"] != packet["name"] or marked["lean"] != instrument(packet["lean"], spans):
        raise ValueError("Instrumented source differs from the selected spans")
    check_graph(packet)
    check_graph(marked)
    labels = {f"atlasMark{i}": span for i, span in enumerate(spans)}
    kinds = marked["kind"]
    edges = marked["children"]

    @cache
    def compare(i, j):
        # The elaborated identity is ((atlasMarkN α) argument). Its implicit
        # type is instrumentation, so only its argument survives erasure.
        if kinds[j] == 5:
            fn, arg = edges[j]
            if kinds[fn] == 5:
                head, _ = edges[fn]
                label = marked["payloads"][head].get("name")
                if kinds[head] == 4 and label in labels:
                    return ((labels[label], "", i),) + compare(i, arg)
        if packet["kind"][i] != kinds[j] or payload(packet, i) != payload(marked, j):
            raise ValueError(f"Marker erasure changed the expression at original node {i}")
        hits = []
        for port, left, right in zip(PORTS[kinds[j]], packet["children"][i], edges[j], strict=True):
            for span, suffix, node in compare(left, right):
                if len(hits) >= 10000:
                    raise ValueError("Too many marked paths for this small-theorem exporter")
                hits.append((span, "/" + port + suffix, node))
        return tuple(hits)

    paths = {s: {} for s in spans}
    for root in ("type", "value"):
        for span, suffix, node in compare(packet[root], marked[root]):
            paths[span][root + suffix] = node
    if not all(paths.values()):
        raise ValueError("A marker did not survive elaboration")
    return paths
