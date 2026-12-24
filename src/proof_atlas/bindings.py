"""Resolve a variable occurrence and find contrasts without expanding the proof tree."""

from .tracing import PORTS


def binding(packet, route):
    root, *steps = route.split("/")
    if root not in ("type", "value"):
        raise ValueError("Invalid route root")
    path = root
    node = packet[root]
    scope = []
    for step in steps:
        fields = PORTS[packet["kind"][node]]
        if step not in fields:
            raise ValueError("Invalid binding path")
        if step == "body":
            scope.append((path, node))
        node = packet["children"][node][fields.index(step)]
        path += "/" + step
    if packet["kind"][node] != 0:
        raise ValueError("Select a bound variable")
    index = packet["payloads"][node].get("index")
    if type(index) is not int or not 0 <= index < len(scope):
        raise ValueError("Invalid variable index")
    path, binder = scope[-1 - index]
    kind = packet["kind"][binder]
    info = packet["payloads"][binder]
    name = info["declName"] if kind == 8 else info["binderName"]
    return dict(
        route=route,
        node=node,
        index=index,
        binder=path,
        name=name,
        kind={6: "lambda", 7: "forall", 8: "let"}[kind],
        domain=path + ("/type" if kind == 8 else "/domain"),
        entry=path + "/body",
    )


def contrasts(packet, route):
    selected = binding(packet, route)
    entry = selected["entry"]
    result = dict(selected=selected, same_node=None, same_binder=None)
    root = route.split("/")[0]
    other = "value" if root == "type" else "type"
    # None follows the unique prefix toward the selected body. -1 is outside.
    # Inside, depth counts intervening binders, sufficient for either predicate.
    stack = [(packet[other], other, -1), (packet[root], root, None)]
    seen = set()
    while stack:
        node, path, depth = stack.pop()
        if depth is not None:
            if (node, depth) in seen or (depth == -1 and result["same_node"]):
                continue
            seen.add((node, depth))
        kind = packet["kind"][node]
        if kind == 0:
            level = packet["payloads"][node]["index"]
            if type(level) is not int or level < 0:
                raise ValueError("Invalid variable index")
            if node == selected["node"] and level != depth and not result["same_node"]:
                result["same_node"] = binding(packet, path)
            if level == depth and level != selected["index"] and not result["same_binder"]:
                result["same_binder"] = binding(packet, path)
            if result["same_node"] and result["same_binder"]:
                break
        for port, child in reversed(list(zip(PORTS[kind], packet["children"][node], strict=True))):
            target = path + "/" + port
            if depth is None:
                next_depth = None
                if target == entry:
                    next_depth = 0
                elif not entry.startswith(target + "/"):
                    next_depth = -1
            else:
                next_depth = depth + int(depth >= 0 and port == "body")
            stack.append((child, target, next_depth))
    return result
