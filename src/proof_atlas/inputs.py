"""Match a common statement/proof binder prefix and count explicit references."""

import json
from pathlib import Path

from .project import verify_packet
from .tracing import PORTS, check_graph, source_routes


def free_counts(packet):
    """Free de Bruijn indices at each node, with expanded occurrence multiplicities."""
    counts = []
    for node, kind in enumerate(packet["kind"]):
        row = {}
        if kind == 0:
            index = packet["payloads"][node]["index"]
            if type(index) is not int or index < 0:
                raise ValueError("Invalid bound variable index")
            row[index] = 1
        for port, child in zip(PORTS[kind], packet["children"][node], strict=True):
            for index, count in counts[child].items():
                outer = index - int(port == "body")
                if outer >= 0:
                    row[outer] = row.get(outer, 0) + count
        counts.append(row)
    if counts[packet["type"]] or counts[packet["value"]]:
        raise ValueError("Unbound variable in declaration")
    return counts


def first_use(packet, counts, node, path):
    """Follow the first ordered child containing the current binder."""
    depth = 0
    while packet["kind"][node] != 0:
        for port, child in zip(PORTS[packet["kind"][node]], packet["children"][node], strict=True):
            target = depth + int(port == "body")
            if counts[child].get(target):
                node, depth, path = child, target, path + "/" + port
                break
        else:
            raise ValueError("Missing counted reference")
    if packet["payloads"][node]["index"] != depth:
        raise ValueError("Wrong bound variable")
    return path


def same_domain(packet, left, right, levels, depth):
    """Match outer variables by binder position, keeping nested binders local."""
    kinds, children, data = packet["kind"], packet["children"], packet["payloads"]
    seen = set()
    todo = [(left, right, 0)]
    while todo:
        a, b, inner = todo.pop()
        if (a, b, inner) in seen:
            continue
        seen.add((a, b, inner))
        kind = kinds[a]
        if kind != kinds[b]:
            return False
        if kind == 0:
            idx = data[a]["index"]
            if idx < inner:
                expected = idx
            elif idx - inner < len(levels):
                expected = inner + depth - 1 - levels[-1 - (idx - inner)]
            else:
                return False
            if data[b]["index"] != expected:
                return False
            continue
        if a != b and data[a] != data[b]:
            if kind != 8 or (data[a] | {"nondep": None}) != (data[b] | {"nondep": None}):
                return False
        for port, x, y in zip(PORTS[kind], children[a], children[b], strict=True):
            todo.append((x, y, inner + int(port == "body")))
    return True


def exists_branch(packet, statement, proof, levels, depth):
    """Recognize the sole branch of Exists.casesOn with a constant result type."""
    kind, children = packet["kind"], packet["children"]
    node = proof
    args = []
    for _ in range(5):
        if kind[node] != 5:
            return None
        node, arg = children[node]
        args.append(arg)
    if kind[node] != 4 or packet["payloads"][node]["name"] != "Exists.casesOn":
        return None
    branch, _, motive, _, _ = args
    if kind[motive] != 6 or kind[branch] != 6 or kind[children[branch][1]] != 6:
        return None
    target = children[motive][1]
    while kind[target] == 10:
        target = children[target][0]
    if not same_domain(packet, statement, target, levels, depth + 1):
        return None
    return children[children[branch][1]][1]


def result_expression(packet, statement, proof, levels, depth, path):
    """Describe the residual proof expression without inferring any lambda uses."""
    kinds, children = packet["kind"], packet["children"]
    args = []
    cursor = proof
    while kinds[cursor] == 5:
        cursor, arg = children[cursor]
        args.append(arg)
    if kinds[cursor] != 4:
        return None
    name = packet["payloads"][cursor]["name"]
    result = dict(
        statement="type" + "/body" * len(levels),
        proof=path,
        head=path + "/fn" * len(args),
        name=name,
        arity=len(args),
    )
    if name in ("Eq.mp", "Eq.mpr") and len(args) == 4:
        slot = 0 if name == "Eq.mp" else 1
        target = args[2 + slot]
        route = path + "/fn" * (2 + slot) + "/arg"
        while kinds[target] == 10:
            target = children[target][0]
            route += "/expr"
        if same_domain(packet, statement, target, levels, depth):
            result.update(target=route, equality=path + "/fn/arg", transported=path + "/arg")
    return result


def input_report(packet):
    """Pair only a contiguous prefix whose input types agree under binder alignment."""
    check_graph(packet)
    counts = free_counts(packet)
    kind, children = packet["kind"], packet["children"]
    statement, proof = packet["type"], packet["value"]
    rows = []
    levels = []
    depth = 0
    path = "value"
    branch = None
    result = None
    definitions = []
    position = ""
    while kind[statement] in (7, 8):
        if kind[statement] == 8:
            declared, value, statement = children[statement]
            if (
                proof is not None
                and kind[proof] == 8
                and all(
                    same_domain(packet, a, b, levels, depth)
                    for a, b in zip((declared, value), children[proof][:2], strict=True)
                )
            ):
                definitions.append(dict(statement="type" + position + "/value", proof=path + "/value"))
                levels.append(depth)
                depth += 1
                path += "/body"
                proof = children[proof][2]
            else:
                proof = None
            position += "/body"
            continue
        domain, body = children[statement]
        row = dict(
            name=packet["payloads"][statement]["binderName"],
            statement="type" + position + "/domain",
            binder=None,
            references=None,
            first_use=None,
        )
        while proof is not None:
            if kind[proof] == 8:
                proof = children[proof][2]
                depth += 1
                path += "/body"
                continue
            if kind[proof] == 5 and branch is None:
                branch_body = exists_branch(packet, statement, proof, levels, depth)
                if branch_body is not None:
                    proof = branch_body
                    branch = path
                    path += "/arg/body/body"
                    depth += 2
                    continue
            break
        row["match"] = None
        if proof is not None and kind[proof] == 6:
            if depth == len(levels) and children[proof][0] == domain:
                row["match"] = "identical"
            elif same_domain(packet, domain, children[proof][0], levels, depth):
                row["match"] = "aligned"
        if row["match"]:
            levels.append(depth)
            row["binder"] = path
            if definitions:
                row["definitions"] = definitions.copy()
            if branch:
                row["branch"] = branch
            path += "/body"
            depth += 1
            proof = children[proof][1]
            row["references"] = counts[proof].get(0, 0)
            if row["references"]:
                row["first_use"] = first_use(packet, counts, proof, row["binder"] + "/body")
        else:
            if proof is not None:
                result = result_expression(packet, statement, proof, levels, depth, path)
            proof = None
        rows.append(row)
        statement = body
        position += "/body"
    return dict(inputs=rows, result=result)


def inputs(packet):
    return input_report(packet)["inputs"]


def mapped_inputs(statement, packet, traces):
    """Only attach editorial premises to whole, traced outer input types."""
    selected = [item for item in statement.get("alignment", []) if "premises" in item]
    if not selected:
        return {}
    rows = {r["statement"]: r for r in inputs(packet)}
    result = {}
    for item in selected:
        premises = item["premises"]
        if (
            not isinstance(premises, list)
            or not premises
            or len(set(premises)) != len(premises)
            or any(p == statement["id"] or p not in statement.get("rests_on", []) for p in premises)
        ):
            raise ValueError("Input premises must identify distinct cited statements")
        span = item["lean"]
        matches = [rows[path] for path in traces.get(span, {}) if path in rows]
        if len(matches) != 1 or span in result:
            raise ValueError("Expected one traced outer input type for " + span)
        result[span] = dict(matches[0], premises=premises)
    return result


def inspect_inputs(project, index):
    root = Path(project)
    terms = json.loads((root / "atlas.json").read_bytes())
    if not 0 <= index < len(terms):
        raise ValueError("Unknown theorem index")
    term = terms[index]
    packet = verify_packet(root / f"terms/{index}.gz", term, terms)
    report = input_report(packet)
    rows = report["inputs"]
    if (root / "annotations.json").is_file():
        from .project import validate

        validate(root, packets=True)
        plan = json.loads((root / "annotations.json").read_bytes())
        statement = next(s for s in plan["statements"] if s["id"] == term["claim"])
        mapped = mapped_inputs(statement, packet, source_routes(packet) if "trace" in packet else {})
        by_path = {r["statement"]: dict(span=span, premises=r["premises"]) for span, r in mapped.items()}
        for row in rows:
            row.update(by_path.get(row["statement"], {}))
    return dict(name=term["name"], sha=term["sha"], **report)
