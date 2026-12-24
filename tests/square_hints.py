"""Extract distinct explicit square hints for the pinned Goedel fixture only."""
import ast
import hashlib
import json
import re
import sys


def formula(node):
    if isinstance(node, ast.BinOp):
        op = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Div: "/", ast.Pow: "^"}[type(node.op)]
        return f"({formula(node.left)}{op}{formula(node.right)})"
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Constant) and isinstance(node.value, int):
        return str(node.value)
    if isinstance(node, ast.Call) and node.func.id == "sqrt" and len(node.args) == 1:
        return f"sqrt({formula(node.args[0])})"
    raise ValueError(ast.dump(node))


def hints(text):
    body = text.split("theorem ")[-1].split(":= by", 1)[-1]
    code = re.sub(r"/-.*?-/|--[^\n]*", "", body, flags=re.S)
    values = re.findall(r"\bsq_nonneg\s+\(([^()]*)\)", code)
    assert len(values) == len(re.findall(r"\bsq_nonneg\b", code))
    result = set()
    for value in values:
        value = re.sub(r"Real\.sqrt (\w+)", r"sqrt(\1)", value).replace("^", "**")
        result.add(formula(ast.parse(value, mode="eval").body))
    return sorted(result)


if __name__ == "__main__":
    with open(sys.argv[1]) as source:
        scripts = json.load(source)
    selected = json.load(sys.stdin)
    output = {}
    for row in scripts:
        name = row["problem_id"]
        if name in selected:
            text = row["full_proof"]
            assert hashlib.sha256(text.encode()).hexdigest() == selected[name]
            output[name] = hints(text)
    assert set(output) == set(selected)
    print(json.dumps(output))
