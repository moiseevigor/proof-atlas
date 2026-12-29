"""Figures as data. A project describes a figure; the reader's own code draws it. Formulas are parsed here and in figure.js by the same grammar and never executed."""

import hashlib
import itertools
import json
import math
import re
from pathlib import Path

SCHEMA = "AtlasFigures/1"
FILE = "figures.json"
CURVE = "curve/1"
FUNCS = {n: getattr(math, n) for n in ("sqrt", "sin", "cos", "tan", "exp", "log")} | {"abs": abs}
FORMULA, FUNCTIONS, PARAMS, STEPS, DEPTH, FIGURES = 200, 12, 3, 400, 40, 40
NAME = re.compile(r"[a-z][a-z0-9]{0,11}")
COMMON = {"id", "renderer", "title", "article", "claim", "passage", "term", "alt", "fallback"}
FIELDS = COMMON | {"params", "sample", "functions", "derivatives", "integral", "ends", "steps", "axes", "conditions"}


def parse(text, names):
    """numbers, names, + - * / ^, parentheses and FUNCS; returns a function of a dict of values."""
    if not isinstance(text, str) or len(text) > FORMULA or not text.isascii():
        raise ValueError(f"must be plain text of up to {FORMULA} characters")
    tokens = re.findall(r"[0-9]+(?:\.[0-9]+)?|[A-Za-z][A-Za-z0-9_]*|\S", text)
    at = depth = 0

    def take(t):
        nonlocal at
        if at < len(tokens) and tokens[at] == t:
            at += 1
            return True
        return False

    def deeper(f):
        nonlocal depth
        depth += 1
        if depth > DEPTH:
            raise ValueError("is nested too deeply")
        try:
            return f()
        finally:
            depth -= 1

    def total():
        a = product()
        while True:
            if take("+"):
                a = (lambda l, r: lambda s: l(s) + r(s))(a, product())
            elif take("-"):
                a = (lambda l, r: lambda s: l(s) - r(s))(a, product())
            else:
                return a

    def product():
        a = sign()
        while True:
            if take("*"):
                a = (lambda l, r: lambda s: l(s) * r(s))(a, sign())
            elif take("/"):
                a = (lambda l, r: lambda s: l(s) / r(s))(a, sign())
            else:
                return a

    def sign():
        if take("-"):
            a = deeper(sign)
            return lambda s: -a(s)
        a = atom()
        if take("^"):
            b = deeper(sign)
            return lambda s: math.pow(a(s), b(s))
        return a

    def atom():
        nonlocal at
        t = tokens[at] if at < len(tokens) else "end"
        at += 1
        call = FUNCS.get(t) if at < len(tokens) and tokens[at] == "(" else None
        if t == "(" or call:
            if call:
                at += 1
            a = deeper(total)
            if not take(")"):
                raise ValueError("is missing )")
            return (lambda s: call(a(s))) if call else a
        if t[0].isdigit():
            n = float(t)
            return lambda s: n
        if t in names:
            return lambda s: s[t]
        raise ValueError(f"has an unknown word: {t}")

    f = deeper(total)
    if at < len(tokens):
        raise ValueError(f"has an unexpected {tokens[at]}")

    def value(s):
        try:
            return float(f(s))
        except (ArithmeticError, ValueError):
            return math.nan

    return value


def _number(v):
    return isinstance(v, (int, float)) and not isinstance(v, bool) and math.isfinite(v)


class Curve:
    """curve/1: y against x, its curvature k along x, and one integral over x against the first parameter."""

    def __init__(self, d, need):
        text = lambda v, n=300: isinstance(v, str) and 0 < len(v.strip()) <= n
        need(not set(d) - FIELDS, "", f"has unknown fields: {', '.join(sorted(set(d) - FIELDS))}")
        for k in ("params", "functions", "sample", "integral", "derivatives"):
            need(isinstance(d.get(k), dict), k, "must be an object")
        need(1 <= len(d["params"]) <= PARAMS, "params", f"must hold 1 to {PARAMS} inputs")
        need(3 <= len(d["functions"]) <= FUNCTIONS, "functions", f"must hold 3 to {FUNCTIONS} formulas")
        self.d, sample = d, d["sample"]
        self.x = sample.get("name")
        inputs = [*d["params"].items(), (self.x, sample)]
        for n, p in inputs:
            need(isinstance(n, str) and NAME.fullmatch(n) and n not in FUNCS, f"input {n!r}", "needs a short name in small letters")
            need(isinstance(p, dict) and not set(p) - {"name", "label", "unit", "min", "max", "step", "default"}, n, "has unknown fields")
            need(text(p.get("label"), 60) and ("unit" not in p or text(p["unit"], 20)), n, "needs a label; a unit is optional text")
            need(all(_number(p.get(k)) for k in ("min", "max", "step", "default")), n, "needs numbers for min, max, step and default")
            need(p["min"] < p["max"] and p["step"] > 0 and p["min"] <= p["default"] <= p["max"], n, "needs min < max, a positive step and a default inside them")
        names = [n for n, _ in inputs]
        need(len({*names, *d["functions"]}) == len(names) + len(d["functions"]), "functions", "use a name twice")
        need({"y", "dy", "k"} <= set(d["functions"]), "functions", "must name y, dy and k")
        self.run = []

        def formula(field, value):
            try:
                return parse(value, names)
            except ValueError as error:
                need(False, field, str(error))

        for n, value in d["functions"].items():
            need(NAME.fullmatch(n) and n not in FUNCS, f"functions.{n}", "needs a short name in small letters")
            self.run.append((n, formula(f"functions.{n}", value)))
            names.append(n)
        whole = d["integral"]
        need(set(whole) == {"label", "of", "steps"} and text(whole["label"], 60), "integral", "must hold label, of and steps")
        n = whole["steps"]
        need(isinstance(n, int) and not isinstance(n, bool) and 2 <= n <= STEPS and n % 2 == 0, "integral.steps", f"must be an even number from 2 to {STEPS}")
        self.cost = formula("integral.of", whole["of"])
        need(d["derivatives"].get("dy") == "y" and all(g in d["functions"] and f in d["functions"] for g, f in d["derivatives"].items()), "derivatives", "must name dy as the derivative of y, and only formulas of this figure")
        ends = d.get("ends", [])
        need(isinstance(ends, list) and len(ends) <= 4 and all(_number(e) and sample["min"] <= e <= sample["max"] for e in ends), "ends", "must list up to 4 points inside the range")
        need("axes" not in d or (isinstance(d["axes"], list) and len(d["axes"]) == 2 and all(text(a, 40) for a in d["axes"])), "axes", "must name the horizontal and the vertical coordinate")
        need("conditions" not in d or text(d["conditions"]), "conditions", "must be text of up to 300 characters")
        steps = d.get("steps", [])
        need(isinstance(steps, list) and len(steps) <= 8, "steps", "must list up to 8 places")
        ranges = dict(inputs)
        for i, s in enumerate(steps):
            need(isinstance(s, dict) and not set(s) - {"text", "at", "route"} and text(s.get("text"), 80) and isinstance(s.get("at"), dict), f"steps[{i}]", "must hold text and at, and may hold route")
            need(all(k in ranges and _number(v) and ranges[k]["min"] <= v <= ranges[k]["max"] for k, v in s["at"].items()), f"steps[{i}].at", "must give inputs inside their ranges")
            need("route" not in s or (d.get("term") and isinstance(s["route"], str) and re.fullmatch(r"(type|value)(/[a-z]+)*", s["route"])), f"steps[{i}].route", "must be a path in the figure's Lean term")
        self._sampled(need)

    def at(self, values, x):
        s = {**values, self.x: float(x)}
        for n, f in self.run:
            s[n] = f(s)
        return s

    def integrate(self, values, steps):
        a, b = self.d["sample"]["min"], self.d["sample"]["max"]
        w = (b - a) / steps
        return w / 3 * sum(self.cost(self.at(values, a + i * w)) * (1 if i in (0, steps) else 4 if i % 2 else 2) for i in range(steps + 1))

    def _sampled(self, need):
        """Finite everywhere it is sampled, and a stated derivative agrees with the slope of its function. A numerical comparison, never a proof."""
        ps, a, b = self.d["params"], self.d["sample"]["min"], self.d["sample"]["max"]
        e = (b - a) * 1e-5
        for case in itertools.product(*[(p["min"], (p["min"] + p["max"]) / 2, p["max"]) for p in ps.values()]):
            v = dict(zip(ps, map(float, case)))
            for i in range(21):
                u = a + (b - a) * i / 20
                now = self.at(v, u)
                bad = next((n for n, _ in self.run if not math.isfinite(now[n])), None)
                need(bad is None, f"functions.{bad}", f"has no finite value at {self.x} = {u:.4g}, {v}")
                need(math.isfinite(self.cost(now)), "integral.of", f"has no finite value at {self.x} = {u:.4g}, {v}")
                if 0 < i < 20:
                    left, right = self.at(v, u - e), self.at(v, u + e)
                    for g, f in self.d["derivatives"].items():
                        slope = (right[f] - left[f]) / (2 * e)
                        need(abs(slope - now[g]) <= 1e-4 * (1 + abs(now[g])), f"functions.{g}", f"is not the derivative of {f} at {self.x} = {u:.4g}, {v}")

    def svg(self):
        """The still picture: y at the default inputs."""
        d, s = self.d, self.d["sample"]
        v = {n: float(p["default"]) for n, p in d["params"].items()}
        pts = [(s["min"] + (s["max"] - s["min"]) * i / 120) for i in range(121)]
        ys = [self.at(v, x)["y"] for x in pts]
        lo, hi = min(ys), max(ys)
        hi = hi if hi > lo else lo + 1
        X = lambda x: 62 + (x - s["min"]) / (s["max"] - s["min"]) * 284
        Y = lambda y: 202 - (y - lo) / (hi - lo) * 180
        axes = [a.replace("&", "&amp;").replace("<", "&lt;") for a in d.get("axes", [self.x, "y"])]
        line = "L".join(f"{X(x):.1f} {Y(y):.1f}" for x, y in zip(pts, ys))
        ticks = "".join(f'<text x="{X(x):.1f}" y="220" text-anchor="middle">{x:.3g}</text>' for x in (s["min"], s["max"])) + "".join(
            f'<path class="g" d="M62 {Y(y):.1f}H346"/><text x="56" y="{Y(y) + 4:.1f}" text-anchor="end">{y:.3g}</text>' for y in (lo, hi))
        return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 360 250"><style>text{{font:12px Arial,sans-serif;fill:#52666d}}.g{{stroke:#d7dfdc}}.l{{fill:none;stroke:#00675e;stroke-width:2}}</style>'
                f'{ticks}<path class="l" d="M{line}"/><text x="204" y="242" text-anchor="middle">{axes[0]}</text><text x="14" y="112" transform="rotate(-90 14 112)" text-anchor="middle">{axes[1]}</text></svg>\n')


def check(doc, books, decls, editions, sha, need):
    """Each figure belongs to one passage of this edition and, when it names a term, to that compiled declaration. A figure of an unknown renderer is kept: the reader shows its still picture."""
    need(set(doc) == {"schema", "figures"} and doc["schema"] == SCHEMA, "schema", f"must be {SCHEMA}")
    rows = doc["figures"]
    need(isinstance(rows, list) and 0 < len(rows) <= FIGURES, "figures", f"must list 1 to {FIGURES} figures")
    text = lambda v, n: isinstance(v, str) and 0 < len(v.strip()) <= n
    seen = set()
    for i, d in enumerate(rows):
        where = f"figures[{i}]"
        need(isinstance(d, dict), where, "must be an object")
        at = lambda ok, field, why: need(ok, f"{where}.{field}" if field else where, why)
        at(isinstance(d.get("id"), str) and re.fullmatch(r"[a-z0-9-]{1,40}", d["id"]) and d["id"] not in seen, "id", "must be 1 to 40 small letters, digits or hyphens, used once")
        seen.add(d["id"])
        at(text(d.get("title"), 120) and text(d.get("alt"), 600), "alt", "and title must both be text: alt says what the figure shows")
        at(isinstance(d.get("renderer"), str) and re.fullmatch(r"[a-z-]{1,30}/[0-9]{1,3}", d["renderer"]), "renderer", "must be a name and a version, such as curve/1")
        at(isinstance(d.get("fallback"), str) and re.search(r"\.(svg|png|webp)$", d["fallback"]) and d["fallback"] in sha, "fallback", "must name a still picture (.svg, .png or .webp) of this version")
        book = next((b for b, bk in enumerate(books) if bk["file"] == d.get("article")), None)
        at(book is not None, "article", "must name a manuscript of this version")
        claim = next((j for j, c in enumerate(books[book]["claims"] + books[book]["passages"]) if c["id"] == d.get("claim")), None)
        at(claim is not None, "claim", "must name a statement of that manuscript")
        at(d.get("passage") == editions[f"{book}-{claim}"]["html"], "passage", "was made for another text of this statement. Look at the figure again, then run proof-atlas figures")
        if "term" in d:
            t = d["term"]
            at(isinstance(t, dict) and set(t) == {"name", "sha"}, "term", "must hold name and sha")
            row = next((x for x in decls if x["name"] == t["name"]), None)
            at(row is not None and decls.index(row) in (books[book]["claims"] + books[book]["passages"])[claim]["ids"], "term.name", "must be a Lean result linked to this statement")
            at(row["sha"] == t["sha"], "term.sha", "was made for another compilation of this Lean result. Look at the figure again, then run proof-atlas figures")
        if d["renderer"] == CURVE:
            Curve(d, at)


def routes(root, doc, terms, packet):
    """The proof positions a figure points at exist in the archived term."""
    from .tracing import PORTS

    for d in doc["figures"]:
        paths = [s["route"] for s in d.get("steps", []) if d["renderer"] == CURVE and "route" in s]
        if not paths:
            continue
        i = next(i for i, t in enumerate(terms) if t["name"] == d["term"]["name"])
        z = packet(root / f"terms/{i}.gz", terms[i], terms)
        for path in paths:
            first, *rest = path.split("/")
            node = z[first]
            try:
                for port in rest:
                    node = z["children"][node][PORTS[z["kind"][node]].index(port)]
            except (IndexError, ValueError):
                raise ValueError(f"{FILE}: {d['id']} names {path}, which is not in {d['term']['name']}") from None


def add(project, plan):
    """Put a plan's figures into an edition: fill in the digests, draw a missing still picture, pin the file. The author has looked at each figure beside its statement."""
    from . import CONFIG

    root = Path(project)
    doc = json.loads(Path(plan).read_bytes())
    books, terms, editions, config = (json.loads((root / n).read_bytes()) for n in ("books.json", "atlas.json", "read/editions.json", CONFIG))

    def need(ok, field, why):
        if not ok:
            raise ValueError(f"{field} {why}")

    need(isinstance(doc, dict) and isinstance(doc.get("figures"), list), "The plan", "must hold a list of figures")
    drawn = {}
    for d in doc["figures"]:
        need(isinstance(d, dict), "A figure", "must be an object")
        d.setdefault("article", books[0]["file"])
        book = next((b for b, bk in enumerate(books) if bk["file"] == d["article"]), None)
        need(book is not None, "article", "must name a manuscript of this version")
        claim = next((j for j, c in enumerate(books[book]["claims"] + books[book]["passages"]) if c["id"] == d.get("claim")), None)
        need(claim is not None, "claim", "must name a statement of that manuscript")
        d["passage"] = editions[f"{book}-{claim}"]["html"]
        if isinstance(d.get("term"), str):
            row = next((t for t in terms if t["name"] == d["term"]), None)
            need(row is not None, "term", "must name a Lean result of this version")
            d["term"] = {"name": row["name"], "sha": row["sha"]}
        if "fallback" not in d and d.get("renderer") == CURVE:
            need(isinstance(d.get("id"), str) and re.fullmatch(r"[a-z0-9-]{1,40}", d["id"]), "id", "must be 1 to 40 small letters, digits or hyphens")
            d["fallback"] = f"figures/{d['id']}.svg"
            drawn[d["fallback"]] = Curve(d, need).svg()
    doc = {"schema": SCHEMA, **doc}
    names = {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()} | set(drawn)
    check(doc, books, terms, editions, names, need)      # nothing is written when the plan is wrong
    for name, svg in drawn.items():
        (root / name).parent.mkdir(exist_ok=True)
        (root / name).write_text(svg)
    raw = (json.dumps(doc, indent=1, ensure_ascii=False) + "\n").encode()
    (root / FILE).write_bytes(raw)
    config.setdefault("pins", {})["figures"] = hashlib.sha256(raw).hexdigest()
    (root / CONFIG).write_text(json.dumps(config, indent=1, ensure_ascii=False) + "\n")
    return len(doc["figures"])
