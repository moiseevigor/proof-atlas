"""Check displayed sums using exact polynomial arithmetic without executing formulas."""
import ast
from fractions import Fraction
import json
import sys
import re


def add(a, b):
    result = a.copy()
    for key, value in b.items():
        result[key] = result.get(key, 0) + value
        if not result[key]:
            del result[key]
    return result


def multiply(a, b):
    result = {}
    for u, x in a.items():
        for v, y in b.items():
            key = tuple(sorted(u + v))
            result[key] = result.get(key, 0) + x * y
    return {k: v for k, v in result.items() if v}


ATOMS = ('exp', 'sqrt', 'floor', 'cast', 'sin', 'cos')


def polynomial(node):
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
        if node.func.id not in ATOMS or len(node.args)!=1 or node.keywords:
            raise ValueError
        # Identical applications may cancel. No analytic identity is assumed.
        return {(ast.dump(node),): Fraction(1)}
    if isinstance(node, ast.Name):
        return {(node.id,): Fraction(1)}
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return {(): Fraction(node.value)} if node.value else {}
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return multiply({(): -1}, polynomial(node.operand))
    if not isinstance(node, ast.BinOp):
        raise ValueError
    a, b = polynomial(node.left), polynomial(node.right)
    if isinstance(node.op, ast.Add):
        return add(a, b)
    if isinstance(node.op, ast.Sub):
        return add(a, multiply({(): -1}, b))
    if isinstance(node.op, ast.Mult):
        return multiply(a, b)
    if isinstance(node.op, ast.Div):
        if set(b) == {()}:
            return multiply(a, {(): Fraction(1) / b[()]})
        # The whole quotient is an atom. Never clear a symbolic denominator.
        return {(ast.dump(node),): Fraction(1)}
    if isinstance(node.op, ast.Pow) and isinstance(node.right, ast.Constant) and 0 <= node.right.value <= 16:
        result = {(): Fraction(1)}
        for _ in range(node.right.value):
            result = multiply(result, a)
        return result
    raise ValueError


def cancels(terms):
    total = {}
    for term in terms:
        text = term['text'].replace('×', '*').replace('−', '-').replace('^', '**')
        # Encode each complete Lean identifier injectively before Python parsing.
        text = re.sub(r"[^\W\d]\w*", lambda m: m[0] if m[0] in ATOMS else "v" + m[0].encode().hex(), text)
        try:
            total = add(total, polynomial(ast.parse(text, mode='eval').body))
        except (ValueError, SyntaxError):
            return False
    return not total


assert cancels([{'text': '(a − b) ^ 2'}, {'text': '−(a*a − 2*a*b + b*b)'}])
assert not cancels([{'text': '1/3'}, {'text': '−(1/4)'}])
assert not cancels([{'text': '…'}])
assert cancels([{'text': 'ε₁'}, {'text': '−(ε₁)'}])
assert not cancels([{'text': 'ε₁'}, {'text': '−(ε1)'}])
assert cancels([{'text': 'exp(x) − exp(x)'}])
assert not cancels([{'text': 'sqrt(x) ^ 2 − x'}])
assert not cancels([{'text': 'floor(x) − floor(y)'}])
assert cancels([{'text': 'a / b − a / b'}])
assert not cancels([{'text': 'x / x − 1'}])
assert not cancels([{'text': 'sin(x) − cos(x)'}])
assert cancels([{"text": "sin(x) − sin(x)"}])
rows = json.load(sys.stdin)
assert len(rows) == 24
for r in rows:
    if r.get('failed'):
        print(r['name'], 'failed')
        continue
    r['body'] = int(r['body'])
    r['blocks'] = len(r['sums'])
    r['terms'] = sum(len(c['terms']) for c in r['sums'])
    r['verified'] = sum(cancels(c['terms']) for c in r['sums'])
    r['covered'] = (not r['truncated'] and r['verified'] == r['contradictions'] > 0
                    and r['visible'] == r['used'] and r['linked'] == r['squares'])
    print(r['name'], r['body'], r['verified'], r['contradictions'], r['terms'], r['covered'])
for label in ['linarith', 'nlinarith', 'all']:
    group = [r for r in rows if not r.get('failed') and label in (r['tactic'], 'all')]
    print(label, len(group), {k: sum(r[k] for r in group) for k in (
        'body', 'stored', 'contradictions', 'blocks', 'terms', 'verified', 'used',
        'visible', 'squares', 'linked', 'covered', 'truncated')})
