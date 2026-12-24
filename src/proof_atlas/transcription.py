"""Shared Lean decimal decoder and exact statement paths for embedded input rows."""

DECIMAL_PARSER = """    let space := fun (c : Char) => c == ' ' || c.toNat == 9
    let trim := fun (cs : List Char) => ((cs.dropWhile space).reverse.dropWhile space).reverse
    let decimal := fun (cs : List Char) =>
      let ds := (trim cs).map Char.toNat
      if ds.isEmpty || (ds.head? == some 48 && ds.length > 1) ||
          !(ds.all (fun d => 48 ≤ d && d ≤ 57)) then none
      else some (ds.foldl (fun n d => 10*n + (d-48)) 0)
"""


def row_routes(packet, side, binder):
    from .tracing import PORTS

    node, path = packet["type"], "type"
    while packet["kind"][node] == 8 and packet["payloads"][node]["declName"] != binder:
        node = packet["children"][node][2]
        path += "/body"
    if packet["kind"][node] != 8:
        raise ValueError("Missing compiled row list")
    stack = [(packet["children"][node][1], path + "/value")]
    found = []
    while stack:
        node, path = stack.pop()
        kind = packet["kind"][node]
        payload = packet["payloads"][node]
        if kind == 9 and payload["literalKind"] == "strVal":
            found.append(dict(text=payload["value"], line=side["first_line"] + len(found), route=path))
        for port, child in reversed(list(zip(PORTS[kind], packet["children"][node], strict=True))):
            stack.append((child, path + "/" + port))
    if [r["text"] for r in found] != side["raw_lines"]:
        raise ValueError("Compiled row strings differ from the manuscript")
    return found
