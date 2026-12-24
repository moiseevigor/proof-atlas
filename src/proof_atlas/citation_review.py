"""Compare a pinned reading position with a candidate edition without transferring judgments."""

from collections import deque
from html import escape
from functools import partial
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.parse import parse_qsl, urlsplit

from .citation_links import _fragment, support_pin
from .project import build, validate, verify_packet
from .replay import canonical
from .tracing import PORTS, check_graph
from .study import ASSETS


class Index:
    def __init__(self, root):
        self.root = Path(root)
        self.rows = {r["path"]: r["sha256"] for r in validate(self.root)}
        self.fragment = partial(_fragment, self.rows, support=support_pin(self.root, self.rows))
        self.books = json.loads((self.root / "books.json").read_bytes())
        self.terms = json.loads((self.root / "atlas.json").read_bytes())

    def claim(self, book, claim):
        if not 0 <= book < len(self.books) or not 0 <= claim < len(self.books[book]["claims"]):
            raise ValueError("Unknown citation position")
        b = self.books[book]
        item = b["claims"][claim]
        if item["kind"] == "passage":
            raise ValueError("Expected a reading view")
        lines = (self.root / b["file"]).read_bytes().decode().replace("\r\n", "\n").split("\n")
        if item["end"] > len(lines):
            raise ValueError("Statement extends past the source")
        return dict(
            book=book,
            claim=claim,
            file=b["file"],
            source=b["sha"],
            key=item["id"],
            title=item["title"],
            scope=item.get("scope", ""),
            kind=item["kind"],
            lines=[item["line"], item["end"]],
            excerpt="\n".join(lines[item["line"] - 1 : item["end"]]),
            html=self.rows[f"read/{book}-{claim}.html"],
            declarations=[self.terms[i]["name"] for i in item["ids"]],
            lean_sources={
                name: digest
                for name, digest in self.rows.items()
                if name.startswith("lean/") and name.endswith(".lean")
            },
            link=self.fragment(book, claim),
        )

    def packet(self, index):
        packet = verify_packet(self.root / f"terms/{index}.gz", self.terms[index], self.terms)
        check_graph(packet)
        return packet


def coordinates(old, url):
    args = parse_qsl(urlsplit(url).fragment, keep_blank_values=True, strict_parsing=True)
    fields = dict(args)
    if not {"book", "claim", "anchor"} <= fields.keys():
        raise ValueError("Expected a pinned citation fragment")
    book, claim = int(fields["book"]), int(fields["claim"])
    before = old.claim(book, claim)
    index = int(fields["id"]) if "id" in fields else None
    route = fields.get("route")
    if index is not None:
        if index not in old.books[book]["claims"][claim]["ids"] or not route:
            raise ValueError("Missing or unrelated Lean occurrence")
    expected = old.fragment(book, claim, index, route)
    if sorted(args) != sorted(parse_qsl(expected[1:])):
        raise ValueError("Citation does not match the original edition")
    return before, index, route


def position(packet, route):
    root, *steps = route.split("/")
    if root not in ("type", "value"):
        return None
    node = packet[root]
    binders = []
    path = root
    for step in steps:
        kind = packet["kind"][node]
        ports = PORTS[kind]
        if step not in ports:
            return None
        if step == "body":
            binders.append((path, node))
        node = packet["children"][node][ports.index(step)]
        path += "/" + step
    return node, binders


def first_change(a, b, left, right, path):
    """Shortest differing occurrence. Compare paired DAG nodes without expanding shared trees."""
    queue = deque([(left, right, path)])
    seen = set()
    while queue:
        x, y, route = queue.popleft()
        if (x, y) in seen:
            continue
        seen.add((x, y))
        k = a["kind"][x]
        if k != b["kind"][y] or canonical(a["payloads"][x]) != canonical(b["payloads"][y]):
            return route
        for port, u, v in zip(PORTS[k], a["children"][x], b["children"][y], strict=True):
            queue.append((u, v, route + "/" + port))
    return None


def scope_change(a, b, left, right):
    for (path, x), (other, y) in zip(left, right, strict=True):
        kind = a["kind"][x]
        if (
            path != other
            or kind != b["kind"][y]
            or canonical(a["payloads"][x]) != canonical(b["payloads"][y])
        ):
            return path
        for port, u, v in zip(PORTS[kind], a["children"][x], b["children"][y], strict=True):
            if port != "body":
                change = first_change(a, b, u, v, path + "/" + port)
                if change:
                    return change
    return None


def label(packet, path):
    node = position(packet, path)[0]
    kind = packet["kind"][node]
    kinds = [
        "Bound variable",
        "Free variable",
        "Metavariable",
        "Universe",
        "Constant",
        "Application",
        "Lambda",
        "Forall",
        "Let",
        "Literal",
        "Metadata",
        "Projection",
    ]
    payload = packet["payloads"][node]
    for key in ("name", "binderName", "declName", "value", "index"):
        if key in payload:
            return f"{kinds[kind]} · {payload[key]}"
    return kinds[kind]


def compare(old, new, url):
    before, i, route = coordinates(old, url)
    result = dict(
        before=before,
        after=None,
        scope="Exact archive comparison only. Review the interpretation and imported definitions independently.",
    )
    if i is not None:
        a = old.packet(i)
        left = position(a, route)
        if left is None:
            raise ValueError("Missing original Lean occurrence")
        term = old.terms[i]
        before.update(
            index=i,
            name=term["name"],
            module=term["module"],
            object=term["hash"],
            packet=term["sha"],
            quote=term["quote"],
            term_scope=term["scope"],
            route=route,
            occurrence=old.fragment(before["book"], before["claim"], i, route),
        )
    matches = [
        (u, v)
        for u, book in enumerate(new.books)
        if book["file"] == before["file"]
        for v, item in enumerate(book["claims"])
        if item["id"] == before["key"] and item["kind"] != "passage"
    ]
    if len(matches) != 1:
        return dict(result, status="ambiguous claim" if matches else "missing claim")
    u, v = matches[0]
    after = new.claim(u, v)
    result.update(
        after=after,
        status="claim candidate",
        changed=[key for key in before if key in after and key != "link" and before[key] != after[key]],
    )
    if "lean_sources" in result["changed"]:
        result["changed_sources"] = sorted(
            name
            for name in before["lean_sources"].keys() | after["lean_sources"].keys()
            if before["lean_sources"].get(name) != after["lean_sources"].get(name)
        )
    if i is None:
        return result
    targets = [j for j in new.books[u]["claims"][v]["ids"] if new.terms[j]["name"] == term["name"]]
    if len(targets) != 1:
        return dict(result, status="ambiguous declaration" if targets else "missing declaration")
    j = targets[0]
    revised = new.terms[j]
    b = new.packet(j)
    after.update(
        index=j,
        name=revised["name"],
        module=revised["module"],
        object=revised["hash"],
        packet=revised["sha"],
        quote=revised["quote"],
        term_scope=revised["scope"],
    )
    result["changed"].extend(
        k for k in ("index", "module", "object", "packet", "quote", "term_scope") if before[k] != after[k]
    )
    delta = {}
    for root in ("type", "value"):
        delta[root] = first_change(a, b, a[root], b[root], root)
    right = position(b, route)
    if right is None:
        result["status"] = "missing route"
    else:
        after.update(route=route, occurrence=new.fragment(u, v, j, route))
        delta["selected"] = first_change(a, b, left[0], right[0], route)
        delta["binders"] = scope_change(a, b, left[1], right[1])
        result["status"] = "occurrence candidate"
    result["differences"] = {}
    for key, path in delta.items():
        result["differences"][key] = (
            None
            if path is None
            else dict(
                route=path,
                labels=[label(a, path), label(b, path)],
                before=old.fragment(before["book"], before["claim"], i, path),
                after=new.fragment(u, v, j, path),
            )
        )
    return result


def page(result):
    css = "".join((ASSETS / file).read_text() for file in ("study.css", "table.css", "comparison.css"))
    old, new = result["before"], result["after"]

    def link(side, fragment, title):
        return f'<a href="{side}/{escape(fragment)}">{escape(title)}</a>'

    rows = ""
    for side, entry in (("before", old), ("after", new)):
        if not entry:
            continue
        a, b = entry["lines"]
        links = link(side, entry["link"], "Read claim")
        if "occurrence" in entry:
            links += link(
                side, entry["occurrence"], "Inspect cited step" if side == "before" else "Inspect same path"
            )
        rows += f'<section><small>{"Original" if side=="before" else "Candidate"} · {escape(entry["file"])} · Lines {a}–{b}</small><h2>{escape(entry["title"])}</h2><nav>{links}</nav><details><summary>Manuscript lines</summary><code>{escape(entry["excerpt"])}</code></details></section>'
    changes = ""
    if new:
        fields = {
            "book": "book position",
            "claim": "claim position",
            "source": "whole manuscript",
            "lines": "line numbers",
            "excerpt": "selected lines",
            "html": "rendered argument",
            "declarations": "linked declarations",
            "lean_sources": "edition Lean files",
            "module": "Lean module",
            "object": "compiled object",
            "packet": "expression packet",
            "quote": "evidence quotation",
            "term_scope": "declaration scope",
            "index": "declaration index",
        }
        changed = ", ".join(fields.get(k, k) for k in result["changed"])
        changes = (
            "<p>Changed fields include " + escape(changed) + ".</p>"
            if changed
            else "<p>The compared claim fields match.</p>"
        )
    if result.get("changed_sources"):
        changes += (
            "<details><summary>Changed Lean files across the edition</summary><ul>"
            + "".join(f"<li>{escape(name)}</li>" for name in result["changed_sources"])
            + "</ul></details>"
        )
    if "definitions" in result:
        from .definition_review import panel

        changes += panel(result["definitions"], old, new)
    comparison = ""
    if "differences" in result:
        comparison = "<h2>Lean expressions</h2><p>Open the first differing position in either reader. A matching subtree can refer to a different surrounding binder. Names and generated suffixes count as syntax.</p>"
        for key, title in (
            ("selected", "Selected expression"),
            ("binders", "Enclosing binders"),
            ("type", "Full statement"),
            ("value", "Full proof body"),
        ):
            if key not in result["differences"]:
                continue
            delta = result["differences"][key]
            if delta is None:
                comparison += f"<p><strong>{title}</strong> · Same exported syntax</p>"
                continue
            first, second = delta["labels"]
            links = link("before", delta["before"], "Original · " + first) + link(
                "after", delta["after"], "Candidate · " + second
            )
            comparison += f'<section><strong>{title}</strong> · Difference at <code>{escape(delta["route"])}</code><nav>{links}</nav></section>'
    return f"""<!doctype html><html lang="en" class="study_reader"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Citation review · Proof Atlas</title><style>{css}</style><body>
<header>Proof Atlas <span>Citation review</span></header>
<article class="study_comparison"><small>{escape(result["status"])}</small>
<h1>{escape(old["name"] if "name" in old else old["title"])}</h1>
<p>{escape(result["scope"])}</p>{changes}{rows}{comparison}
<footer><a href="comparison.json">Full comparison</a></footer></article></body></html>"""


def compare_link(original, candidate, url, *, site=None, compile_sources=False, lean="lean", cases=()):
    if cases and not compile_sources:
        raise ValueError("Concrete cases require --compile for both trusted editions")

    def review(a, b):
        old, new = Index(a), Index(b)
        result = compare(old, new, url)
        if compile_sources:
            from .definition_review import compare_definitions

            result["definitions"] = compare_definitions(old, new, result, lean, cases)
            result["scope"] = (
                "Lean recompiled both editions and checked the listed inputs. Review how each formal test represents the manuscript claim."
                if cases
                else "Lean recompiled both editions. Review the interpretation of any changes to local definitions."
            )
        return result

    if site is None:
        return review(original, candidate)
    output = Path(site).resolve()
    if output.exists() or any(output.is_relative_to(Path(p).resolve()) for p in (original, candidate)):
        raise ValueError("Choose a fresh site outside both editions")
    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=output.parent) as tmp:
        staged = Path(tmp) / "site"
        build(original, staged / "before")
        build(candidate, staged / "after")
        result = review(staged / "before", staged / "after")
        (staged / "index.html").write_text(page(result), encoding="utf-8")
        (staged / "comparison.json").write_text(
            json.dumps(result, indent=2, ensure_ascii=False), encoding="utf-8"
        )
        staged.rename(output)
    return result
