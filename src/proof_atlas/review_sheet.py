"""The LaTeX of a review copy: ideas on the left, the article in the centre, Lean on the right.

Run through review_pdf.latex(), which passes the options in `o`: edition, book, link, lean (the project's own Lean folder), folder (where the
article's figures and references are found from). It leaves the document in `document` and the counts in `counts`.

The centre is the edition's own .tex, word for word, so every number and reference is LaTeX's own. Left and right come from the edition's data.
A numbered mark in the text and the same number on the right belong together. Lean code keeps every character of its source but spaces and line
breaks, and the last lines here refuse to finish when it does not. The colours come from the rules below, not from Lean."""
import json
import re
import unicodedata
import urllib.parse
from pathlib import Path

load = lambda n, d=None: json.loads((o.edition / n).read_text()) if (o.edition / n).exists() else d
books, decls, conf, facts = load("books.json"), load("atlas.json"), load("atlas.config.json"), load("references.json", {"works": {}, "facts": []})
bk, tale = books[o.book], conf["story"][o.book]
lines = (o.edition / bk["file"]).read_text().split("\n")
claims, every = bk["claims"], bk["claims"] + bk["passages"]
if lines[0].startswith(r"\endinput"): raise ValueError(f"{bk['file']} was written in Markdown. A review copy needs a LaTeX article.")
whole = any(l.startswith(r"\begin{document}") for l in lines)      # a fragment gets a preamble of its own

# ---------- plain words with Unicode formulas -> LaTeX ----------
SUB = str.maketrans("₀₁₂₃₄₅₆₇₈₉₊₋ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓ", "0123456789+-aehijklmnoprstuvx"); SUP = str.maketrans("⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻ⁿⁱ", "0123456789+-ni")
SUBS, SUPS = "₀₁₂₃₄₅₆₇₈₉₊₋ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓ", "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻ⁿⁱ"
OPS = "=<>≤≥≠±∓×·∈∉⊂⊆∪∩→↦∞∂∇√∑∏∫≡≈−+/|*^∧∨¬∀∃∘ℝℤℕℂ𝕋′″"
FUN = {"sin", "cos", "tan", "exp", "log", "det", "min", "max", "sn", "cn", "dn", "am", "arcsin", "arctan"}
esc = lambda s: re.sub("([ℰ\U0001d400-\U0001d7ff]+)", r"{\\fallback \1}", plainesc(s))
plainesc = lambda s: re.sub(r"([#$%&_{}])", r"\\\1", s.replace("\\", r"\textbackslash ")).replace("~", r"\textasciitilde ").replace("^", r"\textasciicircum ")
greek = lambda c: "GREEK" in unicodedata.name(c, "")

ACCENT = {"\u0307": "dot", "\u0308": "ddot", "\u0304": "bar", "\u0302": "hat", "\u0303": "tilde"}
def math(s):
    # Escape literal text before generating any TeX grouping braces.
    s = s.replace("{", r"\{").replace("}", r"\}").replace("$", r"\$")
    s = re.sub("(.)([\u0302-\u0304\u0307\u0308])", lambda m: rf"\{ACCENT[m[2]]}{{{m[1]}}}", s)      # a combining accent typed after its letter: the math font has none
    s = re.sub(r"_([A-Za-z]{2,})", r"_{\\mathrm{\1}}", s)
    s = re.sub(f"([{SUBS}]+)", lambda m: "_{" + m[1].translate(SUB) + "}", s); s = re.sub(f"([{SUPS}]+)", lambda m: "^{" + m[1].translate(SUP) + "}", s)
    s = re.sub(r"(?<![A-Za-z\\{])([a-z]{2,6})(?![A-Za-z])", lambda m: rf"\operatorname{{{m[1]}}}" if m[1] in FUN else m[1], s)
    s = re.sub(r"√(\([^()]*\)|\w)", lambda m: r"\sqrt{" + m[1].strip("()") + "}", s)
    s = s.replace("−", "-").replace("′", "'").replace("·", r"\cdot ").replace("*", r"\cdot ").replace("%", r"\%").replace("&", r"\&").replace("#", r"\#")
    return s

def mathy(w):
    core = w.strip("(),.;:[]{}?!’'\"")
    if not core: return False
    if re.fullmatch(r"[b-zB-HJ-Z]['′]?", core) or re.fullmatch(r"[\[(][\w.+−-]+,[\w.+−-]+[\])][,.;:]?", w): return True
    if core in OPS and core not in "·": return True
    if core.strip("|").endswith(("′", "´")) and len(core) < 6: return True
    if any(greek(c) or c in SUBS + SUPS or c in "=<>≤≥≠±∈∞∂√≡ℝℤℕ" for c in core): return True
    return bool(re.fullmatch(r"[\d.]*[a-zA-Z]?[+/−*|^\d]*[a-zA-Z]?\(?[a-zA-Z\d]?\)?", core)) and any(c in core for c in "+−*/|^(") and not re.fullmatch(r"[A-Za-z]\)?", core) or bool(re.fullmatch(r"\d+[a-zA-Z]{1,2}", core))

def prose(s):
    """Words stay words; a run of formula tokens becomes one formula."""
    s = " ".join(re.sub(r"`([^`]*)`", r"\1", s).split()); out, run = [], []
    def flush():
        if not run: return
        t = " ".join(run); run.clear(); head = re.match(r"^[(\[]*", t)[0]; tail = re.search(r"[.,;:?!’'\"]*$", t)[0]
        body = t[:len(t) - len(tail)] if tail else t
        pre = ""
        while body.count("(") + body.count("[") > body.count(")") + body.count("]") and body[:1] in "([": pre += body[0]; body = body[1:]
        post = ""
        while body.count(")") + body.count("]") > body.count("(") + body.count("[") and body[-1:] in ")]": post = body[-1] + post; body = body[:-1]
        out.append(pre + "$" + math(body) + "$" + post + tail)
    ws, depth = s.split(" "), 0
    for i, w in enumerate(ws):
        num = re.fullmatch(r"[(\[]?\d[\d.]*[)\]},.]*", w)
        if mathy(w) or (depth > 0 and re.fullmatch(r"[\w(),.\[\]−+*/]{1,4}", w)) or (run and num) or (num and i + 1 < len(ws) and ws[i + 1][:1] in "=<>≤≥+−" and ws[i + 1]): 
            run.append(w); depth += sum(w.count(c) for c in "([") - sum(w.count(c) for c in ")]")
            if depth <= 0 and w[-1:] in ",.;:?!": flush(); depth = 0
        else: flush(); depth = 0; out.append(esc(w))
    flush(); return " ".join(out).replace('"', "''")

# ---------- Lean ----------
KEYS = set("local scoped notation infix prefix theorem lemma def abbrev structure class inductive instance let have fun by where variable if then else in show from noncomputable private protected match with extends open do return deriving".split())
TOK = re.compile(r"""(?P<com>--[^\n]*|/-.*?-/)|(?P<nl>\n[ \t]*)|(?P<sp>[ \t]+)|(?P<num>\d+(?:\.\d+)?)|(?P<id>(?:[^\W\d]|_)[\w'!?₀-₉ₐ-ₜᵢ-ᵪ]*(?:\.(?:[^\W\d]|_)[\w'!?₀-₉ₐ-ₜᵢ-ᵪ]*)*)|(?P<op>:=|<\|>|<\||\|>|<;>|=>|∃!|!\[|\#\[|//|\+\+|::|\.\.|∀ᶠ|∃ᶠ|.)""", re.S | re.X)
SPACED, LOGIC, TYPES = set("= ≠ < ≤ > ≥ ∈ ∉ ∧ ∨ ↔ → : := => ↦ ∩ ∪ ⊆ ⊂ ∣ ≡".split()), set("∀ ∃ ∃! ∧ ∨ ↔ → ¬ ∀ᶠ ∃ᶠ".split()), set("ℝ ℕ ℤ ℚ ℂ Prop Type Set Fin Matrix Finset".split())
RELATION = set("= ≠ < ≤ > ≥ ∈ ∉ ∧ ∨ ∀ ∃ ∃! ↔ ¬ ⊆ ∣".split())
lex = lambda s: [(m.lastgroup, m[0]) for m in TOK.finditer(s)]
solid = lambda toks: [x for x in toks if x[0] not in ("sp", "nl")]
OPEN, SHUT = {"(", "[", "{", "⟨", "![", "#[", "⌊", "⌈"}, {")", "]", "}", "⟩", "⌋", "⌉"}

# Names are resolved as Lean resolves them: by namespace and `open`, and `x.name` by the type of x. No answer means no link; a wrong link is worse than none.
project, parents, opened, spaces = {}, {}, {}, {}      # full name -> [(full name, file, line, words above it, source, private)]; structure -> what it extends; file -> opened names; (file, line) -> namespace
own = {f.name for f in (o.edition / "lean").glob("*.lean")}; more = [f for f in sorted(o.lean.glob("*.lean")) if f.name not in own] if o.lean else []
for f in sorted((o.edition / "lean").glob("*.lean")) + more:
    src = f.read_text().split("\n"); stack = []
    for i, l in enumerate(src):
        if m := re.match(r"(?:noncomputable )?(namespace|section)\b\s*(\S*)", l): stack.append(m[2] if m[1] == "namespace" else "")
        elif re.match(r"end\b", l) and stack: stack.pop()
        elif m := re.match(r"open (?!.*\bin$)(?:scoped )?([^(]+)", l): opened.setdefault(f.name, set()).update(m[1].split())
        spaces[f.name, i + 1] = ".".join(filter(None, stack))
        m = re.match(r"(?:@\[[^\]]*\]\s*)?((?:noncomputable\s+|private\s+|protected\s+)*)(def|abbrev|structure|class|inductive)\s+([^\s({\[:]+)", l)
        if not m: continue
        j = i + 1
        while j < len(src) and src[j].strip() and not re.match(r"(theorem|lemma|def|end|namespace|section|/-|@\[|noncomputable|private|instance|abbrev|structure)\b", src[j]) and not src[j].startswith("/-"): j += 1
        k, doc = i - 1, ""
        if i and src[k].rstrip().endswith("-/"):
            while k > 0 and "/-" not in src[k]: k -= 1
            doc = "" if "/--" not in src[k] else " ".join(" ".join(src[k:i]).replace("/--", "").replace("-/", "").split())
        full = ".".join(filter(None, [spaces[f.name, i + 1], m[3]])); body = "\n".join(src[i:j])
        project.setdefault(full, []).append((full, f.name, i + 1, doc, body, "private" in m[1]))
        if m[2] in ("structure", "class") and (e := re.search(r"\bextends\s+(.*?)(\bwhere\b|:=|$)", body, re.S)): parents[full.split(".")[-1]] = re.findall(r"[A-Z][\w.]*", e[1])
lets = []
wanted, printed, frozen = {}, [], False      # definitions the shown code uses; every (source, printed) pair, for the exactness check
here = {"file": "", "space": "", "types": {}}      # where the code being printed stands
def find(name):
    ps = here["space"].split(".") if here["space"] else []; around = [".".join(ps[:n]) for n in range(len(ps), -1, -1)]
    for q in around + [".".join(filter(None, [p, x])) for x in opened.get(here["file"], ()) for p in around]:
        c = [x for x in project.get(".".join(filter(None, [q, name])), []) if x[1] == here["file"] or not x[5]]
        c = [x for x in c if x[1] == here["file"]] or c
        if len(c) == 1: return c[0]
def member(ty, w):
    """`x.w` for x of type ty, looking through what ty extends; `x.toY` leads to Y itself."""
    if re.match(r"to[A-Z]", w) and (y := find(w[2:])): return y
    todo, seen = [ty], set()
    while todo:
        s = todo.pop(0).split(".")[-1]
        if s in seen: continue
        seen.add(s); todo += parents.get(s, [])
        c = [x for full, xs in project.items() if full == f"{s}.{w}" or full.endswith(f".{s}.{w}") for x in xs if not x[5]]
        if len(c) == 1: return c[0]
def link(x):
    if not x: return None
    if frozen: return f"{x[1]}:{x[2]}" if (x[0], x[1]) in wanted else None
    wanted[x[0], x[1]] = x; return f"{x[1]}:{x[2]}"
def typed(toks):
    """name -> type, for every binder (x y : T ...)."""
    s, out = solid(toks), {}
    for i, (k, v) in enumerate(s):
        if v in ("(", "{", "∃", "∀", "∃!", "fun"):
            j = i + 1
            while j < len(s) and s[j][0] == "id" and s[j][1] not in KEYS: j += 1
            if j + 1 < len(s) and s[j][1] == ":" and s[j + 1][0] == "id": out.update({s[n][1]: s[j + 1][1] for n in range(i + 1, j)})
    return out

def bound(toks):
    """Names a statement introduces itself: binders, let, fun, quantifiers."""
    out, s = set(), solid(toks)
    for i, (k, v) in enumerate(s):
        if v in ("(", "{", "∃", "∀", "∃!", "fun", "let", "⟨", "∑", "∏", "∀ᶠ", "∃ᶠ", "⦃"):
            j, names = i + 1, []
            while j < len(s) and (s[j][0] == "id" and s[j][1] not in KEYS and "." not in s[j][1] or s[j][1] in ("(", "{")): names += [s[j][1]] * (s[j][0] == "id"); j += 1
            if j < len(s) and (s[j][1] in (":", ":=", ",", "=>", "↦", "∈") or v == "let"): out.update(names)
    return out

def word(k, v, names, file, head):
    e = lambda s: re.sub("([ℓℰ⋃⋂⟪⟫\U00010000-\U0010ffff]+)", r"{\\fallback \1}", plainesc(s)).replace(r"\_", r"\_\lbr ")
    if k == "com": return rf"\lcom{{{e(v)}}}"
    if k == "num": return rf"\lnum{{{e(v) if len(v) < 13 else (chr(92) + 'allowbreak ').join(re.findall(r'.{1,8}', v))}}}"
    if k == "op": return rf"\lkey{{{e(v)}}}" if v in LOGIC else e(v)
    if v in KEYS: return rf"\lkey{{{v}}}"
    if head: return rf"\lname{{{e(v).replace('.', '.' + chr(92) + 'lbr ')}}}"
    if v in TYPES: return rf"\ltype{{{e(v)}}}"
    parts = v.split("."); out = []; ty = here["types"].get(parts[0]) if parts[0] in names else None
    whole = None if file is None or parts[0] in names else next(((n, x) for n in range(len(parts), 0, -1) if (x := find(".".join(parts[:n])))), None)
    for i, w in enumerate(parts):
        x = None
        if i == 0 and w in names: out.append((r"\lhyp{" if re.match(r"h", w) else r"\lvar{") + e(w) + "}"); continue
        if whole and i == whole[0] - 1: x = whole[1]
        elif ty and file is not None and parts[0] in names: x = member(ty, w); ty = w[2:] if re.match(r"to[A-Z]", w) else None
        to = link(x); out.append(rf"\ldef{{{to}}}{{{e(w)}}}" if to else rf"\ltype{{{e(w)}}}" if parts[0] not in names and w[:1].isupper() else e(w))
    return r".\lbr ".join(out)

def flow(toks, names, file, head=None):
    """One line of code: the source's own tokens in order; only the spaces between them are ours."""
    out, prev, gap, depth = [], None, False, 0
    for k, v in toks:
        if k in ("sp", "nl"): gap = True; continue
        after = prev and (prev[0] in ("id", "num") and prev[1] not in KEYS or prev[1] in SHUT)
        if v in SPACED or (prev and prev[1] in SPACED): gap = True
        if v in "+-" and after: gap = True; k = "bin"
        if prev and prev[0] == "bin": gap = True
        if v in SHUT or v == ",": depth -= v in SHUT; gap = False
        if prev and prev[1] in OPEN: gap = False
        if prev and gap: out.append(rf"\lsp{{{max(0, min(depth, 6))}}}")
        out.append(word("op" if k == "bin" else k, v, names, None if prev and prev[1] in (".", "by") else file, head is not None and v == head))
        if v in OPEN: depth += 1
        prev, gap = (k, v), False
    return "".join(out)

def width(toks): return sum(1 if k in ("sp", "nl") else len(v) for k, v in toks)
WEAK = ["↔", "→", "∨", "∧"]      # weakest first: a line breaks at the operator that groups last, so the layout shows the true grouping
def split(toks, pad):
    first = next((v for k, v in toks if k not in ("sp", "nl")), "")
    if first in ("let", "have"): return [(pad + p, x) for p, x in pieces(toks)]
    while toks and toks[0][0] in ("sp", "nl"): toks = toks[1:]
    while toks and toks[-1][0] in ("sp", "nl"): toks = toks[:-1]
    if not toks: return []
    if width(toks) <= 58 and not any(v in ("let", "have") for _, v in toks): return [(pad, toks)]
    depth, spots = 0, []
    for i, (k, v) in enumerate(toks):
        if depth == 0 and v in ("∃", "∀", "∃!", "∀ᶠ", "∃ᶠ", "fun", "∑", "∏", "if", "let"):
            if i == 0 and v in ("∃", "∀", "∃!", "∀ᶠ", "∃ᶠ"):
                d, end, new = 0, None, True      # several quantifiers in a row share a line while they fit
                for j, (k2, w) in enumerate(toks):
                    if new and k2 not in ("sp", "nl"):
                        if w not in ("∃", "∀", "∃!", "∀ᶠ", "∃ᶠ"): break
                        new = False
                    d += (w in OPEN) - (w in SHUT)
                    if d == 0 and w == ",":
                        if end is not None and width(toks[:j + 1]) > 58: break
                        end, new = j, True
                if end is not None: return [(pad, toks[:end + 1])] + split(toks[end + 1:], pad + 2)
            break      # what follows belongs to this binder, up to the end
        depth += (v in OPEN) - (v in SHUT)
        if depth == 0 and v in WEAK and i < len(toks) - 1: spots.append((WEAK.index(v), i))
    if not spots:
        if not any(v in ("let", "have") for _, v in toks): return [(pad, toks)]
        rows, cur = [], []      # a `let` inside brackets: keep the source's own lines, since a line end closes a `let`
        for x in toks + [("nl", "\n")]:
            if x[0] == "nl":
                if solid(cur): rows.append((pad + 2 * bool(rows), cur))
                cur = []
            else: cur.append(x)
        return rows
    low, at = min(spots)[0], -1; out = []
    for cut in [i for w, i in spots if w == low] + [len(toks) - 1]:
        part = split(toks[at + 1:cut + 1], pad); at = cut
        out += part[:1] + [(p + 2 if p == pad else p, x) for p, x in part[1:]]
    return out

def pieces(toks):
    """The conclusion: every `let` on its own line, then the statement itself."""
    out, i = [], 0
    while True:
        while i < len(toks) and toks[i][0] in ("sp", "nl"): i += 1
        if i >= len(toks) or toks[i][1] not in ("let", "have"): return out + split(toks[i:], 0)
        base = next((len(x[1]) - 1 for x in reversed(toks[:i]) if x[0] == "nl"), min((len(x[1]) - 1 for x in toks[i:] if x[0] == "nl"), default=99)); j, depth = i, 0
        while j < len(toks):
            k, v = toks[j]; depth += (v in OPEN) - (v in SHUT)
            if depth == 0 and (k == "nl" and len(v) - 1 <= base or v == ";"): break
            j += 1
        piece = toks[i:j + (j < len(toks) and toks[j][1] == ";")]; i = j + 1
        if sum(v in ("let", "have") for _, v in piece) > 1:      # a `let` whose value holds further `let`s: keep the source's own lines, since a line end closes each
            rows, cur = [], []
            for x in piece + [("nl", "\n")]:
                if x[0] == "nl":
                    if solid(cur): rows.append((2 * bool(rows), cur))
                    cur = []
                else: cur.append(x)
            out += rows
        else: out.append((0, piece))

def claim(ty, file):
    """Is this type a statement, not an object? True for a definition of the project that returns Prop, and for Mathlib's own predicates."""
    w = ty[0][1] if ty else ""
    if x := find(w): return bool(re.search(r":\s*Prop\b", x[4].split(":=")[0]) or re.search(r":=\s*[∀∃]", x[4]))
    w = w.split(".")[-1]
    return bool(re.match(r"(Is[A-Z]|Continuous|Differentiable|Analytic|Monotone|Antitone|Strict(Mono|Anti)|Has[A-Z]|Tendsto|Summable|Integrable|Measurable|ContDiff|Injective|Surjective|Bijective|Nonempty|Disjoint)", w))

def layout(text, extra, file, sig):
    """[(label, indent, TeX)] for a statement: what is given, what is assumed, what is shown."""
    toks = lex(text); names = extra | bound(toks); s = solid(toks); rows = []
    if not sig:
        head = next((s[i + 1][1] for i in range(len(s) - 1) if s[i][1] in ("def", "abbrev", "structure", "class", "inductive")), None); line, pad = [], 0
        for k, v in toks + [("nl", "\n")]:
            if k == "nl":
                if solid(line): rows.append(("", pad, flow(line, names, file, head)))
                line, pad = [], len(v) - 1
            else: line.append((k, v))
        return rows
    i, depth, start, groups, head = 0, 0, 0, [], next((s[i + 1][1] for i in range(len(s) - 1) if s[i][1] in ("theorem", "lemma", "def")), None)
    while i < len(toks):
        k, v = toks[i]
        if depth == 0 and v == ":": break
        if depth == 0 and v in OPEN | {"⦃"}: groups.append(toks[start:i]) if solid(toks[start:i]) else None; start = i
        depth += (v in OPEN or v == "⦃") - (v in SHUT or v == "⦄"); i += 1
        if depth == 0 and (v in SHUT or v == "⦄"): groups.append(toks[start:i]); start = i
    if solid(toks[start:i]): groups.append(toks[start:i])
    opening, binders = groups[0], groups[1:]
    rows.append(("", 0, flow(opening, names, file, head))); given = []
    def flush():
        if given: rows.append(("given", 2, r"\lsp{0}".join(given))); given.clear()
    for g in binders:
        gs = solid(g); colon = next((j for j, x in enumerate(gs) if x[1] == ":"), len(gs)); who = [x[1] for x in gs[1:colon] if x[0] == "id"]
        if (who and all(re.match(r"h", w) for w in who)) or any(x[1] in RELATION for x in gs[colon:]) or claim(gs[colon + 1:], file): flush(); rows += [("assume", 2 + p, flow(c, names, file)) for p, c in (split(g, 0) if any(v == "let" for _, v in g) else [(0, g)])]
        else: given.append(flow(g, names, file))
    flush()
    if i < len(toks):
        rows[-1] = (*rows[-1][:2], rows[-1][2] + r"\lsp{0}:")
        rows += [("shows" if j == 0 else "", 2 + p, flow(c, names, file)) for j, (p, c) in enumerate(pieces(toks[i + 1:]))]
    return rows

def plain(tex):
    """What a reader of the printed code sees, without spaces."""
    t = re.sub(r"\\ldef\{[^}]*\}", "", tex); t = re.sub(r"\\lsp\{\d\}|\\lbr |\\allowbreak |\\fallback ", "", t); t = re.sub(r"\\textasciicircum ", "^", t); t = re.sub(r"\\textasciitilde ", "~", t)
    t = t.replace(r"\textbackslash ", "\0"); t = re.sub(r"\\l(key|name|type|var|hyp|num|com)(?=\{)", "", t); t = re.sub(r"(?<!\\)[{}]", "", t); return re.sub(r"\s", "", re.sub(r"\\([#$%&_{}])", r"\1", t).replace("\0", "\\"))

def code(text, extra=frozenset(), file="", sig=False, label="", space="", types={}):
    toks = lex(text); here.update(file=file, space=space, types={**types, **typed(toks)}); fields = {m[1] for m in re.finditer(r"^\s+([^\W\d][\w'₀-₉]*)\s*(?=:)", text, re.M)} if not sig else set()
    rows = layout(text, set(extra) | fields, file, sig); lets.append((text, rows)); printed.append((re.sub(r"\s", "", text), plain("".join(r[2] for r in rows)), file))
    last = None; out = []
    for lab, pad, body in rows:
        lab = label or lab; out.append(rf"\codeline{{{lab if lab != last else ''}}}{{{pad}}}{{{body}}}"); last = lab or last
    return "{\\leancode " + "".join(out) + "}"

def scope(src, i):
    """The `variable` lines in force at line i, innermost section last."""
    stack = [[]]
    for ln in src[:i]:
        if re.match(r"(noncomputable )?(section|namespace)\b", ln): stack.append([])
        elif re.match(r"end\b", ln) and len(stack) > 1: stack.pop()
        elif ln.startswith("variable"): stack[-1].append(ln)
    return stack
def signature(d):
    """The statement as written in the file, without its proof, and the variables of its section that it uses."""
    src = (o.edition / "lean" / (d["module"].split(".")[-1] + ".lean")).read_text().split("\n"); i = d["line"] - 1
    text, depth, cut = "\n".join(src[i:i + 80]), 0, None
    for m in re.finditer(r"[(\[{⟨]|[)\]}⟩]|:=|\bwhere\b", text):
        if m[0] in "([{⟨": depth += 1
        elif m[0] in ")]}⟩": depth -= 1
        elif depth == 0:
            ln = text[text.rfind("\n", 0, m.start()) + 1:m.start()]
            if m[0] == ":=" and re.search(r"(^|;|\s)(let|have)\s+[^;]*$", ln): continue
            cut = m.start(); break
    sig = text[:cut].rstrip(); stack = scope(src, i)
    used = [v for vs in stack for v in vs if any(re.search(rf"(?<![\w.]){re.escape(n)}(?![\w])", sig) for g in re.findall(r"[({]([^:(){}]+):", v) for n in g.split())]
    short = {m[1].strip(): ln for ln in src[:i] if (m := re.match(r'(?:local |scoped )?(?:notation|infix[lr]?|prefix)(?::\d+)?\s*"([^"]+)"', ln)) and any(v == m[1].strip() for _, v in lex(sig))}
    return list(short.values()) + used, sig      # a shorthand of the file, such as "A", is shown too: the statement cannot be read without it

marks, count, seen, named = {}, 0, {}, set()      # line of the text -> [(column, first number, last number)]; one numbering for the whole article
DISPLAY = r"(equation|align|gather|multline|eqnarray|flalign)\*?"
def place(at, lo, hi):
    """(line, column) where the clause that holds line `at` ends, outside every formula; inside a display, the end of that display."""
    text = "\n".join(re.sub(r"(?<!\\)%.*", lambda m: " " * len(m[0]), l) for l in lines[lo - 1:hi]); off = [0]
    for l in lines[lo - 1:hi]: off.append(off[-1] + len(l) + 1)
    where = lambda p: next((lo + i, p - off[i]) for i in range(len(off) - 1) if off[i] <= p < off[i + 1])
    here = off[at - lo]; stop = off[at - lo + 1] - 1
    for m in re.finditer(r"\\begin\{" + DISPLAY + r"\}.*?\\end\{" + DISPLAY + r"\}|\\\[.*?\\\]", text, re.S):
        if m.start() <= here < m.end():
            p = m.end() - len(re.search(r"\\end\{[^}]*\}$|\\\]$", m[0])[0])
            while text[p - 1].isspace(): p -= 1
            return where(p - 1)[0], where(p - 1)[1] + 1
    i, inside, depth, last = 0, False, 0, None
    while i < len(text):
        m = re.compile(r"\\begin\{" + DISPLAY + r"\}|\\\[").match(text, i)
        if m:
            if last and i >= stop: return last
            i = re.compile(r"\\end\{" + DISPLAY + r"\}|\\\]").search(text, i).end(); continue
        c = text[i]
        if c == "\\": i += 2; continue
        if c == "$": inside = not inside
        elif not inside and c in "{}": depth += 1 if c == "{" else -1
        elif not inside and depth == 0:
            if text.startswith("\n\n", i) and i >= stop and last: return last
            if c in ",.;:" and (i + 1 >= len(text) or text[i + 1].isspace()) and i >= here:
                last = (where(i)[0], where(i)[1] + 1)
                if i >= stop - 1: return last
        i += 1
    return last

def head(x):
    """Where a statement's own text starts: after \\begin{lemma}[its title]\\label{its label}. A result about the whole statement is marked there."""
    t = "\n".join(lines[x["line"] - 1:x["end"]]); m = re.match(r"\s*\\begin\{[a-z]+\*?\}", t)
    if not m: return None
    i = m.end()
    if m := re.match(r"[ \t]*(%.*)?(\n[ \t]*)?(%.*\n[ \t]*)*\[", t[i:]):      # TeX looks for the title past spaces, comments and one line end
        depth = 0
        for j in range(i + m.end(), len(t)):      # the title ends at the first ] outside braces
            if t[j] == "]" and depth == 0: i = j + 1; break
            depth += (t[j] == "{") - (t[j] == "}")
        else: return None
    if m := re.match(r"[ \t]*\\label\{[^}]*\}", t[i:]): i += m.end()
    return (x["line"] + t.count("\n", 0, i), i - t.rfind("\n", 0, i) - 1)

def lean(c, x, passage=False):
    global count
    top = None if passage else head(x)
    if not x["ids"]: return "" if passage else r"\nolean{No Lean result is linked to this statement.}" + "\n"
    label = "" if passage else conf.get("levels", {}).get(x["id"], "")
    out = [rf"\colhead{{{'In the text' if passage else 'What Lean proves'} · {len(x['ids'])} result{'s' if len(x['ids']) > 1 else ''}}}" + (rf"\level{{{prose(label)}}}" if label else "")]
    if x["scope"]: out.append(rf"\leancovers{{{prose(x['scope'])}}}")
    repeat = []; lo, hi, free, put = x["line"], x["end"], [], []
    local = {}
    for edge in x.get("correspondences", []):
        i = edge["term"]
        label = edge["relation"]
        if edge.get("clauses"):
            label += " · item " + ", ".join(edge["clauses"])
        if not edge.get("first"):
            label += " · missing line range"
        else:
            label += f" · lines {edge['first']}-{edge['last']}"
        if edge.get("scopeTypeHash") != edge["typeHash"]:
            label += " · check Lean type"
        local[i] = dict(decls[i], at=edge.get("first", 0), title=edge["title"],
                        scope=label + ". " + edge["scope"])
    for i in x["ids"]:
        d = local.get(i, decls[i]); n = place(d["at"], lo, hi) if d["source"] == bk["file"] and lo <= d["at"] <= hi else None
        (put if n else free).append((n or (0, 0), d["line"], i))
    brief = []
    if len(free) > 6 and not local: free, brief = [], sorted(free)      # many supporting results: names and links, so that the sheet stays readable
    if free and put and any(i not in seen for _, _, i in free): out.append(r"\leanwhere{About the statement as a whole:}")
    for k, (n, _, i) in enumerate(sorted(free) + sorted(put)):
        d = local.get(i, decls[i]); again = seen.get(i)
        out.append("% Atlas link " + " ".join((x["id"] + " -> " + d["name"]).split()) + "\n")
        if again is None: count += 1; seen[i] = count
        if free and put and k == len(free) and any(j not in seen for _, _, j in put) and out[-1].endswith(('onepiece}', '4.2mm}')): out.append(r"\leanwhere{At a marked clause:}")
        if n == (0, 0) and top: n = top      # about the statement as a whole: its number stands at the head of the statement
        if n != (0, 0): marks.setdefault(n, set()).add(seen[i])
        if again is not None and local:
            out.append(rf"\leanrepeat{{\leanagain{{{again}}}{{{prose(d['title'])}}}}}\leansays{{{prose(d['scope'])}}}")
            continue
        if again is not None: repeat.append(rf"\leanagain{{{again}}}{{{prose(d['title'])}}}"); continue
        url = f"{o.link}{urllib.parse.quote(f'book={o.book}&claim={c}&id={i}&mode=lean', safe='')}" if o.link else ""
        used, sig = signature(d); file = d["module"].split(".")[-1] + ".lean"; space = spaces.get((file, d["line"]), ""); known = {k: v for u in used for k, v in typed(lex(u)).items()}; around = set().union(*(bound(lex(v)) for v in used)) if used else set(); name = esc(d["name"]).replace(".", r".\allowbreak ").replace(r"\_", r"\_\allowbreak ")
        foot = rf"{name} · {esc(d['module'].split('.')[-1])}.lean, line {d['line']}"
        if url: foot = rf"\href{{{url.replace('%', chr(92) + '%')}}}{{{foot}}}"
        result_scope = ""
        if d["scope"] and d["scope"] != x["scope"]:
            result_scope = rf"\leansays{{{prose(d['scope'])}}}"
        whole = "".join(used + [sig]).count("\n") < 28      # a result stays on one page unless it is very long
        out.append((r"\begin{onepiece}" if whole else "") + rf"\leanhead{{{count}}}{{{prose(d['title'])}}}{{{f'mark{count}' if n != (0, 0) else '' if passage else f'claim{c}'}}}" + result_scope + "".join(code(v, around, file, label="context" if n == 0 else r"\relax", space=space, types=known) for n, v in enumerate(used)) + code(sig, around, file, True, space=space, types=known) + rf"\leanfoot{{{foot}}}" + (r"\end{onepiece}" if whole else r"\vspace{4.2mm}"))
    if repeat: out.append(r"\leanrepeat{" + r"\quad ".join(repeat) + "}")
    if brief:
        items = []
        for _, _, i in brief:
            d = decls[i]; named.add(i); url = f"{o.link}{urllib.parse.quote(f'book={o.book}&claim={c}&id={i}&mode=lean', safe='')}".replace("%", r"\%") if o.link else ""
            t = prose(d["title"]); t = rf"\href{{{url}}}{{{t}}}" if url else t; items.append(rf"\supporting{{{t}}}{{{esc(d['module'].split('.')[-1])}.lean, line {d['line']}}}")
        out.append(rf"\leanwhere{{{len(brief)} more results support the statement as a whole. By name:}}" + "".join(items) + r"\vspace{3mm}")
    return "\n".join(out) + "\n"

def definitions():
    """The project's own definitions that the statements above mention: a reader cannot judge a statement without them."""
    global frozen
    for x in list(wanted.values()):      # a structure is not readable without what it extends
        todo = [x]
        while todo:
            y = todo.pop(); here.update(file=y[1], space=spaces[y[1], y[2]])
            for p in parents.get(y[0].split(".")[-1], []) if re.search(r"\b(structure|class)\b", y[4].split("\n")[0]) else []:
                if (z := find(p)) and (z[0], z[1]) not in wanted: wanted[z[0], z[1]] = z; todo.append(z)
    frozen = True
    got = sorted(wanted.values(), key=lambda v: (v[0].split(".")[-1].lower(), v[1])); out = [r"\sheetsection{The Lean definitions used above}{The meaning of a Lean statement rests on these. Each is copied from the project's files.}"]
    for name, f, ln, doc, src, _ in got:
        vs = [v for s in scope(((o.edition / "lean" if f in own else o.lean) / f).read_text().split("\n"), ln - 1) for v in s]
        out.append("% Atlas definition " + " ".join(name.split()) + "\n")
        out.append(rf"\defhead{{{f}:{ln}}}{{{esc(name)}}}" + (rf"\leansays{{{prose(doc)}}}" if doc else "") + code(src, file=f, space=spaces[f, ln], extra={n for v in vs for n in bound(lex(v))}, types={k: ty for v in vs for k, ty in typed(lex(v)).items()}) + rf"\deffoot{{{esc(f)}, line {ln}{'' if f in own else ' · from the project folder, not in the atlas'}}}")
    return "\n".join(out) if got else "", len(got)

# ---------- concepts ----------
starts = [g[0] for g in tale["groups"]]
labels = set(re.findall(r"\\label\{([^}]*)\}", "\n".join(lines)))
number = lambda x: rf"\ref{{{x['id']}}}" if x["id"] in labels else esc(x["number"])
ref = lambda j: rf"{number(every[j])}\enspace {prose(every[j]['title'])}"
def concepts(c, x):
    g = max(i for i, s in enumerate(starts) if s <= c); _, title, why = tale["groups"][g]; first = starts[g] == c; out = []
    out.append(rf"\chain{{{prose(tale['question'])}}}{{{prose(title)}}}{{{x['kind'].capitalize()} {number(x)}}}{{{prose(x['title'])}}}")
    if first: out.append(rf"\concept{{The idea}}{{{prose(why)}}}")
    if s := conf.get("steps", {}).get(x["id"]): out.append(rf"\concept{{How the proof goes}}{{{prose(s)}}}")
    if x.get("cites"): out.append(r"\concept{Rests on}{" + r"\\ ".join(ref(int(j)) for j in x["cites"]) + "}")
    got = [f for f in facts["facts"] if f["kind"] == "source" and any(u["book"] == o.book and u["claim"] == c for u in f["uses"])]
    for f in got:
        w = facts["works"][f["work"]]; who = w["authors"].split(",")[0].split(". ")[-1]
        out.append(rf"\concept{{From outside}}{{\textit{{{esc(who)} {w['year']}{', ' + esc(f['place']) if f['place'] else ''}.}} {prose(f.get('says') or f.get('note') or '')}}}")
    if x.get("used"): out.append(r"\concept{Used by}{" + r"\\ ".join(ref(j) for j in x["used"]) + "}")
    return "\n".join(out) + "\n"

# ---------- rows ----------
begin, end = (next(i for i, l in enumerate(lines) if l.startswith(rf"\{w}{{document}}")) for w in ("begin", "end")) if whole else (-1, len(lines))
# a row never starts inside a list of the article: the columns cannot be switched there. A statement inside one starts its row where the list begins
list_depth, list_start, snap = 0, 0, {}
proof_stack, proof_ends = [], {}
# an article may open or close its lists with macros of its own, such as \bi
LISTS = r"\{(?:itemize|enumerate|description)\}"
MACRO = r"\\(?:(?:re|provide)?newcommand\*?\s*\{?|def\s*)\\([A-Za-z]+)\}?\s*\{\s*\\(begin|end)" + LISTS
macros = {m[1]: m[2] for l in lines for m in re.finditer(MACRO, l)}
LIST = re.compile(rf"\\(begin|end){LISTS}" + "".join(rf"|\\({n})(?![A-Za-z])" for n in macros))
for i, l in enumerate(lines[begin + 1:end], begin + 2):
    if list_depth: snap[i] = list_start
    active = re.split(r"(?<!\\)%", l, maxsplit=1)[0]
    for match in re.finditer(r"\\(begin|end)\{proof\}", active):
        if match[1] == "begin":
            proof_stack.append(i)
        elif proof_stack:
            proof_ends[proof_stack.pop()] = i
    for m in LIST.finditer(re.sub(MACRO, "", active)):
        if (m[1] or macros[m[m.lastindex]]) == "begin": list_start, list_depth = (list_start if list_depth else i), list_depth + 1
        else: list_depth = max(0, list_depth - 1)      # an end whose beginning is not in sight opens nothing
at = {}
for c, x in enumerate(claims): at.setdefault(snap.get(x["line"], x["line"]), []).append(c)
heads = [snap.get(i + 1, i + 1) for i, l in enumerate(lines[:end]) if re.match(r"\\(section|bibliographystyle|begin\{thebibliography)", l) and i > begin]
cuts = set(at) | set(heads)
# what follows a statement and its proof is another piece of the article: it starts a row of its own, so it waits until the statement's Lean results have ended
for x in claims:
    last = x["end"]
    for pa, pb in x.get("proofs") or []:
        if last < pa <= last + 3: last = pb
    nxt = min((u for u in cuts if u > x["line"]), default=end + 1)
    # ProofAtlas/2 gives the start of the proof and its PDF location.
    # Only add a row break when the end of that proof is known.
    if x.get("proof") and last < x["proof"][0] < nxt:
        last = proof_ends.get(x["proof"][0], nxt - 1)
    if last + 1 < nxt and last + 1 not in snap and any(l.strip() for l in lines[last:nxt - 1]): cuts.add(last + 1)
cuts = sorted(cuts)
rows = [(None, begin + 2, cuts[0] - 1 if cuts else end)] + [(at.get(a), a, b - 1) for a, b in zip(cuts, cuts[1:] + [end + 1])]
body = []
for cs, a, b in rows:
    c = cs[0] if cs else None
    L, R = ("".join(concepts(j, claims[j]) for j in cs), "".join(lean(j, claims[j]) for j in cs)) if cs else ("", "")
    R += "".join(lean(len(claims) + k, p, True) for k, p in enumerate(bk["passages"]) if a <= p["line"] <= b)
    if c is None and a == begin + 2:
        L = rf"\chainq{{{prose(tale['question'])}}}\concept{{Where this goes}}{{{prose(tale['lead'])}}}"
        L += r"\concept{The ideas, in order}{" + r"\par ".join(rf"\hangindent=4mm {i}.\enspace {prose(t)}" for i, (_, t, _) in enumerate(tale["groups"], 1)) + "}"
        R = r"\howto" + "\n" + R
    body.append((c, a, b, L, R, cs or []))
marks_by_line = {}
for (line_number, column), numbers in sorted(marks.items()):
    marks_by_line.setdefault(line_number, []).append((column, numbers))
marked = set()
def spans(ns):
    """Each result has a clickable badge and one return destination."""
    badges = []
    for number in sorted(ns):
        if number not in marked:
            badges.append(rf"\marktarget{{{number}}}")
            marked.add(number)
        badges.append(rf"\leanmark{{{number}}}{{{number}}}")
    return "".join(badges)

def outside(path):
    """A file the article takes from beside itself. The edition does not carry it."""
    if not o.folder: raise ValueError(f"{bk['file']} uses {path}. Give the folder the article is in with --folder.")
    return (o.folder / path).resolve().as_posix()
def centre(a, b):
    out = []
    for n in range(a, b + 1):
        l = lines[n - 1]
        start = 0
        parts = []
        for col, numbers in marks_by_line.get(n, []):
            parts.extend((l[start:col], spans(numbers)))
            start = col
        parts.append(l[start:])
        out.append("".join(parts))
    t = "\n".join(out).replace(r"\textwidth", r"\linewidth")
    t = re.sub(r"(\\includegraphics(?:\[[^\]]*\])?\{|\\bibliography\{)([^}]*)\}", lambda m: m[1] + ",".join(outside(p.strip()) for p in m[2].split(",")) + "}", t)
    t = re.sub(r"\\begin\{(figure|table)\}(\[[^\]]*\])?", r"\\begin{\1}[H]", t)
    return t
# `\dot\cP` with \newcommand{\cP}{\mathcal P} works with the classic fonts and fails with unicode-math, where \mathcal takes an argument: brace such bodies
braced = lambda s: re.sub(r"(\\(?:re)?newcommand\*?\{\\\w+\})\{(\\math(?:cal|frak|bb|sf|bf|rm|scr) ?(?:\w|\{\w+\})(?:[_^]\w)?)\}", r"\1{{\2}}", s)
tex = braced("\n".join(lines[:begin])) if whole else r"\documentclass{article}\usepackage{amsmath,amssymb,amsthm,graphicx}\newtheorem{statement}{Statement}" + "".join(
    rf"\newtheorem{{{e}}}[statement]{{{e.capitalize()}}}" for e in sorted({m for l in lines for m in re.findall(r"\\begin\{([a-z]+)\}\[", l)} - {"proof", "statement", "figure", "table", "tabular", "itemize", "enumerate"}))
# a wide page read on a screen wants large type: 14pt where the class has it
tex = re.sub(r"\\documentclass(\[[^\]]*\])?", r"\\documentclass[12pt]", tex).replace(r"\documentclass[12pt]{article}", r"\documentclass[14pt]{extarticle}"); tex = re.sub(r"\\usepackage(\[[^\]]*\])?\{(geometry|microtype)\}\n", "", tex)
tex = re.sub(r"\\usepackage(\[[^\]]*\])?\{hyperref\}", "", tex)
style = (Path(__file__).parent / "review_sheet.tex").read_text()
running_title = esc(conf["name"])
if conf["name"].strip().casefold() != tale["title"].strip().casefold():
    running_title += " · " + prose(tale["title"])
doc = [tex, style, r"\begin{document}", rf"\sheettitle{{{running_title}}}"]; three = False
for k, (c, a, b, L, R, cs) in enumerate(body):
    if not L and not R and (b - a > 40 or lines[a - 1].startswith((r"\bibliographystyle", r"\begin{thebib"))):      # a long stretch with nothing to say beside it takes the whole page, in two columns
        if three: doc.append(r"\end{paracol}"); three = False
        doc += [r"\begin{multicols}{2}", centre(a, b), r"\end{multicols}"]; continue
    if not three: doc.append(r"\begin{paracol}{3}"); three = True
    else: doc.append((r"\rowspace" if cs or lines[a - 1].startswith(r"\section") else "") + r"\switchcolumn[0]*" + (r"[\rowrule]" if c is not None and not (body[k - 1][3] == "" and body[k - 1][2] - body[k - 1][1] < 8) else ""))
    doc += ["".join(rf"\hypertarget{{claim{j}}}{{}}" for j in cs), r"\begin{leftcol}", L, r"\end{leftcol}", r"\switchcolumn", centre(a, b), r"\switchcolumn", r"\begin{rightcol}", R, r"\end{rightcol}"]
if three: doc.append(r"\end{paracol}")
defs, ndefs = definitions()
if defs: doc += [r"\begin{multicols}{2}\RaggedRight\small", defs, r"\end{multicols}"]
doc += [r"\end{document}"]
# a line end closes a `let`: what is printed after one on its line must have stood there in the source, or on deeper lines that continue it
flat, joined = lambda s: re.sub(r"\s", "", s), []
for text, laid in lets:
    ends, ls = [], text.split("\n")
    for n, ln in enumerate(ls):
        for m in re.finditer(r"\blet\b", ln):
            last, col = n, len(ln) - len(ln.lstrip()) if ln.lstrip().startswith("let") else m.start()
            while last + 1 < len(ls) and len(ls[last + 1]) - len(ls[last + 1].lstrip()) > col: last += 1
            ends.append(flat("\n".join([ln[m.start():]] + ls[n + 1:last + 1])))
    for _, _, printed_line in laid:
        for part in printed_line.split(r"\lkey{let}")[1:]:
            if not any(e.startswith("let" + plain(part)) for e in ends): joined.append((plain(part), text))
if joined: raise ValueError(f"{len(joined)} `let` run into the next line: {joined[0][0]} || {joined[0][1]}")
wrong = [p for p in printed if p[0] != p[1]]
if wrong: raise ValueError(f"{len(wrong)} of {len(printed)} printed pieces of Lean differ from the source: {wrong[0]}")
document = "\n".join(doc) + "\n"
counts = {"statements": len(claims), "results": count, "by_name": len(named - set(seen)), "marks": sum(map(len, marks.values())), "definitions": ndefs, "code": len(printed)}
