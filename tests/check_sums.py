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


def grouped_check(block):
    plan = block.get('plan')
    if not plan or not plan['opposite'] or not plan['other']:
        return False
    terms = [block['terms'][i] for i in plan['opposite']]
    return cancels(terms + [{'text':'−('+x['text']+')'} for x in plan['other']])


def check_sign(p):
    rule, value = p['rule'], parse(p['text'])
    assert value is not None
    if rule == 'Hypothesis':
        assert value == parse('('+p['upper']+') − ('+p['lower']+')')
        return p['strict']
    if rule == 'Square':
        assert value == multiply(parse(p['base']), parse(p['base']))
        strict = False
    elif rule == 'Numeral':
        assert p['text'].isdecimal()
        strict = int(p['text']) > 0
    else:
        assert rule in ('Sum','Product') and p['children']
        signs = [check_sign(c) for c in p['children']]
        strict = any(signs) if rule=='Sum' else all(signs)
        total = {} if rule=='Sum' else {(): Fraction(1)}
        for c in p['children']:
            total = (add if rule=='Sum' else multiply)(total,parse(c['text']))
        assert total == value
    assert strict == p['strict']
    return strict


def factor_check(block):
    plan = block['plan']
    factor = plan.get('factor')
    if not factor or len(plan['opposite'])<2:
        return False
    terms = [block['terms'][i]['text'] for i in plan['opposite']]
    base = parse(factor['base'])
    target = parse('(' + plan['upper'] + ') − (' + plan['lower'] + ')')
    assert len(terms) == len(factor['weights']) > 1
    for term, weight in zip(terms, factor['weights']):
        assert parse(term) == multiply(base, parse(weight['text']))
    assert cancels(plan['other'] + [{'text':'−('+factor['expression']+')'}])
    assert len(factor['expression']) < len(' + '.join(terms))
    if not base or not target or set(base) != set(target):
        return False
    ratios = {Fraction(base[k], target[k]) for k in target}
    return next(iter(ratios)) if len(ratios)==1 and min(ratios)>0 else False


def gap_check(block):
    plan = block.get('plan')
    if not plan or len(plan['opposite']) != 1 or not plan['other']:
        return False
    target = parse('(' + plan['upper'] + ') − (' + plan['lower'] + ')')
    weighted = parse(block['terms'][plan['opposite'][0]]['text'])
    if not target or not weighted or set(target) != set(weighted):
        return False
    ratios = {Fraction(weighted[k], target[k]) for k in target}
    if len(ratios)!=1 or min(ratios)<=0:
        return False
    return cancels(plan['other'] + [{'text':'−('+block['terms'][plan['opposite'][0]]['text']+')'}])


# Evaluate the source tree independently of presentation and compare its display.

# Only the explicitly supported real polynomial fragment is interpreted.
# Uninterpreted calls and symbolic divisions are atoms.


def source_ast(t, bindings):
    op = t['op']
    if op == 'var':
        label = t['label']
        if bindings.setdefault(label, t['binder']) != t['binder']:
            raise ValueError('ambiguous printed variable')
        return ast.Name(id='v'+label.encode().hex(),ctx=ast.Load())
    if op in ('nat','OfNat.ofNat'):
        if not re.fullmatch('[0-9]+',t['value']):
            raise ValueError('invalid numeral')
        return ast.Constant(value=int(t['value']))
    args = [source_ast(a, bindings) for a in t['args']]
    binary = {'HAdd.hAdd':ast.Add,'HSub.hSub':ast.Sub,'HMul.hMul':ast.Mult,
              'HDiv.hDiv':ast.Div,'HPow.hPow':ast.Pow}
    if op in binary:
        return ast.BinOp(left=args[0],op=binary[op](),right=args[1])
    if op == 'Neg.neg':
        return ast.UnaryOp(op=ast.USub(),operand=args[0])
    if op in ('Real.sqrt','Real.sin','Real.cos','Real.exp','Int.cast','Int.floor'):
        return ast.Call(func=ast.Name(id=op.split('.')[1],ctx=ast.Load()),args=args,keywords=[])
    raise ValueError(op)


def source_sum(terms):
    total, bindings = {}, {}
    for term in terms:
        value = polynomial(source_ast(term['tree'],bindings))
        if value != parse(term['text']):
            return False
        total = add(total,value)
    return bool(terms) and not total


def parse(raw):
    # Legacy ambiguous negated power bases must never be scored.
    for marker in re.finditer(r'−\(',raw):
        depth = 1
        for i in range(marker.end(),len(raw)):
            depth += (raw[i]=='(')-(raw[i]==')')
            if not depth:
                if raw[i+1:].lstrip().startswith('^'):
                    return None
                break
    text = raw.replace('×', '*').replace('−', '-').replace('^', '**')
    text = re.sub(r"[^\W\d]\w*", lambda m: m[0] if m[0] in ATOMS else "v" + m[0].encode().hex(), text)
    try:
        return polynomial(ast.parse(text, mode='eval').body)
    except (ValueError, SyntaxError):
        return None


def cancels(terms):
    total = {}
    for term in terms:
        value = parse(term['text'])
        if value is None:
            return False
        total = add(total, value)
    return not total
assert not cancels([{'text':'((−(1) ^ 2) + (1 ^ 2))'}])
assert parse('(((−(1)) ^ 2) + (1 ^ 2))') == {(): Fraction(2)}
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
if __name__ == '__main__':
    rows = json.load(sys.stdin)
    assert len(rows) == 24
    for r in rows:
        if r.get('failed'):
            print(r['name'], 'failed')
            continue
        r['body'] = int(r['body'])
        r['blocks'] = len(r['sums'])
        r['terms'] = sum(len(c['terms']) for c in r['sums'])
        r['verified'] = sum(source_sum(c['terms']) for c in r['sums'])
        r['covered'] = (not r['truncated'] and r['verified'] == r['contradictions'] > 0
                        and r['visible'] == r['used'] and r['linked'] == r['squares'])
        r['gap'] = sum(gap_check(c) for c in r['sums'])
        plans = [c['plan'] for c in r['sums'] if c.get('plan')]
        for block in r['sums']:
            if block.get('plan'):
                for sq in block['plan']['weighted']:
                    assert int(sq['weight'])>0
                    assert cancels([block['terms'][sq['index']], {'text': sq['weight']+' × ('+sq['base']+') ^ 2'}])
        r['weighted'] = sum(len(p['weighted']) for p in plans)
        r['plans'] = len(plans)
        r['facts'] = sum(p['hypotheses'] for p in plans)
        r['bases'] = sum(p['squares'] for p in plans)
        r['supports'] = sum(len(p['other']) for p in plans)
        r['traced'] = sum(p['supported'] for p in plans)
        r['strategy'] = (r['covered'] and r['gap']==r['contradictions']==1
                         and plans[0]['contrary'] and r['facts']==r['used'] and r['bases']==r['squares'])
        r['grouped'] = (r['covered'] and len(plans)==r['contradictions']==1
                        and plans[0]['contrary'] and r['facts']==r['used'] and r['bases']==r['squares']
                        and grouped_check(r['sums'][0]))
        r['reused'] = sum(len(p['opposite'])>1 for p in plans)
        scale = r['grouped'] and factor_check(r['sums'][0])
        r['exact'] = scale == 1
        r['factored'] = bool(scale)
        r['combined'] = r['strategy'] or r['factored']
        r['positive'] = r['explained'] = r['eligible'] = 0
        r['normalized'] = r['cyclic'] = 0
        for p in plans:
            for t in p['other']:
                r['eligible'] += t['sign'] != '='
                if t.get('reason'):
                    check_sign(t['reason'])
                    assert parse(t['reason']['text']) == parse(t['text'])
                    r['explained'] += 1
            f = p.get('factor', {})
            if f.get('witness'):
                w = f['witness']
                assert check_sign(w)
                assert parse(w['text']) == parse(' + '.join(t['text'] for t in f['weights']))
                r['normalized'] += bool(w.get('normalized'))
                if w.get('cyclic'):
                    names = w['cyclic']
                    assert len(set(names)) == len(names) == 3
                    rotation = dict(zip(names, names[1:]+names[:1]))
                    rotated = re.sub(r'[^\W\d]\w*', lambda m: rotation.get(m[0],m[0]), w['text'])
                    assert parse(rotated) == parse(w['text'])
                    r['cyclic'] += 1
                assert parse(f['base']) == parse('('+p['upper']+') − ('+p['lower']+')')
                assert multiply(parse(f['base']),parse(f['witness']['text'])) == parse(f['expression'])
                assert cancels(p['other'] + [{'text':'−('+f['expression']+')'}])
                r['positive'] += 1
        r['extended'] = r['combined'] or (r['grouped'] and r['positive']==1)
        r['completeSigns'] = r['extended'] and r['eligible']==r['explained']
        # A local strict support is enough for the contradiction. A
        # reconstructed strict sign must be available for the stronger score.
        r['strictSupport'] = bool(plans and plans[0]['strict'] and any(
            t['sign']=='<' for t in plans[0]['other']))
        r['direct'] = (r['grouped'] and bool(r['strategy'] or r['positive'])
                       and (not plans[0]['strict'] or r['strictSupport']))

        r['priorDirect'] = r['direct'] and (not r['normalized'] or plans[0]['factor']['witness'].get('alreadyPositive',False))
        r['allSigns'] = (r['direct'] and r['explained']==r['eligible']
                         and (not plans[0]['strict'] or any(
                             t.get('reason',{}).get('strict') for t in plans[0]['other'])))
        r['sos'] = r['strategy'] and len(plans[0]['weighted'])==len(plans[0]['other'])
        print(r['name'], r['body'], r['verified'], r['contradictions'], r['terms'], r['covered'], r['combined'], r['positive'], r['explained'], r['eligible'])
    for label in ['linarith', 'nlinarith', 'all']:
        group = [r for r in rows if not r.get('failed') and label in (r['tactic'], 'all')]
        print(label, len(group), {k: sum(r[k] for r in group) for k in (
            'body', 'stored', 'contradictions', 'blocks', 'terms', 'verified', 'used',
            'visible', 'squares', 'linked', 'covered', 'truncated', 'plans', 'gap', 'facts', 'bases', 'supports', 'traced', 'strategy', 'grouped', 'reused', 'weighted', 'sos', 'exact', 'factored', 'combined', 'positive', 'extended', 'explained', 'eligible', 'completeSigns', 'normalized', 'cyclic', 'priorDirect', 'direct', 'allSigns', 'strictSupport')})
