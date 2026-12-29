"""Structural intake adapted from Bistro research/atlas.py."""

import hashlib
import json
import re
from pathlib import Path

CONFIG = "atlas.config.json"
CONTRACT = "ProofAtlas/2"
INDEX = (CONFIG, "books.json", "atlas.json", "read/editions.json")
MAX_INDEX = 25_000_000


def check(rows, body, *, reference_policy=None):
    """Refuse data the reader could not show, naming the file and the field. rows: the version's files with their hashes; body(path): the bytes of one of INDEX.
    It says the data is whole and points at itself correctly; never that a statement or a proof is right."""
    sha = {f["path"]: f["sha256"] for f in rows}

    def need(ok, file, field, why):
        if not ok:
            raise ValueError(f"{file}: {field} {why}. See the ProofAtlas/2 format guide")

    if len(sha) != len(rows):
        raise ValueError("Duplicate project paths")

    def load(name, kind):
        need(name in sha, name, "the file", "is missing")
        raw = body(name)
        need(len(raw) <= MAX_INDEX, name, "the file", f"is over {MAX_INDEX // 1_000_000} MB")
        need(
            hashlib.sha256(raw).hexdigest() == sha[name],
            name,
            "the digest",
            "does not match the supplied bytes",
        )
        try:
            v = json.loads(raw)
        except (ValueError, RecursionError):
            v = None
        need(isinstance(v, kind), name, "the file", f"is not a JSON {'object' if kind is dict else 'list'}")
        return v

    num = (
        lambda v, top=None: isinstance(v, int)
        and not isinstance(v, bool)
        and v >= 0
        and (top is None or v < top)
    )
    text = lambda v: isinstance(v, str) and bool(v.strip())
    conf, books, decls, eds = (
        load(CONFIG, dict),
        load("books.json", list),
        load("atlas.json", list),
        load("read/editions.json", dict),
    )

    for i, d in enumerate(decls):
        at = f"[{i}]"
        need(isinstance(d, dict), "atlas.json", at, "is not an object")
        for k in (
            "name",
            "title",
            "module",
            "sha",
            "path",
            "dep",
            "source",
            "quote",
            "scope",
            "claim",
            "hash",
        ):
            need(isinstance(d.get(k), str), "atlas.json", f"{at}.{k}", "must be text")
        ln = d.get("links")
        need(
            isinstance(ln, dict)
            and all(
                isinstance(ln.get(k), dict)
                and all(j.isascii() and j.isdigit() and len(j) <= 10 and int(j) < len(decls) for j in ln[k])
                for k in ("value", "type")
            ),
            "atlas.json",
            f"{at}.links",
            f"must hold value and type, each naming rows 0 to {len(decls) - 1}",
        )
        lean = f"lean/{d['module'].split('.')[-1]}.lean"
        need(lean in sha, lean, "the file", f"is missing: atlas.json {at}.module names it")
        need(
            f"terms/{i}.gz" in sha,
            f"terms/{i}.gz",
            "the file",
            f"is missing: it holds the compiled proof of {d['name']}",
        )

    need(books, "books.json", "the list", "is empty")
    counts = []
    for b, bk in enumerate(books):
        at = f"[{b}]"
        need(
            isinstance(bk, dict)
            and isinstance(bk.get("file"), str)
            and bk["file"].endswith(".tex")
            and bk["file"] in sha,
            "books.json",
            f"{at}.file",
            "must name a .tex file of this version",
        )
        need(
            sha.get(bk["file"]) == bk.get("sha"),
            "books.json",
            f"{at}.sha",
            f"is not the SHA-256 of {bk['file']} in this version",
        )
        need(
            isinstance(bk.get("claims"), list) and bk["claims"] and isinstance(bk.get("passages"), list),
            "books.json",
            at,
            "must hold claims (at least one) and passages, both lists",
        )
        total = len(bk["claims"]) + len(bk["passages"])
        counts.append(len(bk["claims"]))
        seen = set()
        ed = eds.get(bk["file"])
        need(
            isinstance(ed, dict) and ed.get("source") == bk["sha"],
            "read/editions.json",
            f"[{bk['file']!r}].source",
            "is not the manuscript's SHA-256",
        )
        pdf = str(Path(bk["file"]).with_suffix(".pdf"))
        need(
            ed.get("pdf") == sha.get(pdf),
            "read/editions.json",
            f"[{bk['file']!r}].pdf",
            f"is not the SHA-256 of {pdf} in this version (leave both out when there is no PDF)",
        )
        need(
            pdf in sha or conf.get("pdf") is False,
            CONFIG,
            "pdf",
            f"must be false, because this version has no {pdf}",
        )
        for c, x in enumerate(bk["claims"] + bk["passages"]):
            n = len(bk["claims"])
            at = f"[{b}].claims[{c}]" if c < n else f"[{b}].passages[{c - n}]"
            need(isinstance(x, dict), "books.json", at, "is not an object")
            for k in ("id", "kind", "title"):
                need(text(x.get(k)), "books.json", f"{at}.{k}", "must be text")
            need(
                isinstance(x.get("number"), str) and isinstance(x.get("scope"), str),
                "books.json",
                at,
                "must hold number and scope, both text (scope may be empty)",
            )
            need(x["id"] not in seen, "books.json", f"{at}.id", f"repeats {x['id']!r}")
            seen.add(x["id"])
            need(
                num(x.get("line")) and num(x.get("end")) and 1 <= x["line"] <= x["end"],
                "books.json",
                at,
                "must hold line and end, its first and last line in the .tex file",
            )
            need(
                isinstance(x.get("ids"), list) and all(num(i, len(decls)) for i in x["ids"]),
                "books.json",
                f"{at}.ids",
                f"must list rows of atlas.json ({len(decls)} there), or be empty when no Lean theorem is linked",
            )
            if c < n:
                need(
                    isinstance(x.get("cites"), dict)
                    and all(
                        j.isascii() and j.isdigit() and len(j) <= 10 and int(j) < total for j in x["cites"]
                    )
                    and isinstance(x.get("used"), list)
                    and all(num(j, total) for j in x["used"]),
                    "books.json",
                    at,
                    "must hold cites (an object) and used (a list), naming statements of the same manuscript",
                )
            sp = x.get("spot")
            need(
                isinstance(sp, list)
                and len(sp) == 3
                and num(sp[0])
                and sp[0] >= 1
                and isinstance(sp[1], (int, float))
                and 0 <= sp[1] <= 1,
                "books.json",
                f"{at}.spot",
                "must be [PDF page from 1, height on the page from 0 to 1, line]",
            )
            key = f"{b}-{c}"
            e = eds.get(key)
            if c >= n and e is None:
                need(pdf in sha, "books.json", at, f"is shown in the PDF, so this version must hold {pdf}")
                continue
            need(isinstance(e, dict), "read/editions.json", f"[{key!r}]", "is missing")
            need(
                e.get("source") == bk["sha"]
                and e.get("claim") == x["id"]
                and e.get("lines") == [x["line"], x["end"]]
                and e.get("links") == x["ids"],
                "read/editions.json",
                f"[{key!r}]",
                f"does not match statement {x['id']!r} (source, claim, lines, links)",
            )
            need(
                e.get("html") is not None and sha.get(f"read/{key}.html") == e["html"],
                "read/editions.json",
                f"[{key!r}].html",
                f"is not the SHA-256 of read/{key}.html in this version",
            )

    if any("coverage" in b or any("correspondences" in x for x in b["claims"]) for b in books):
        from .correspondence import validate
        try:
            validate(None, books, decls)
        except (KeyError, AttributeError, IndexError, TypeError) as error:
            raise ValueError(f"books.json: malformed correspondence ({error})") from error

    need(conf.get("schema") == CONTRACT, CONFIG, "schema", f"must be {CONTRACT!r}")
    need(text(conf.get("name")), CONFIG, "name", "must be the atlas's name")
    need(
        isinstance(conf.get("key"), str) and re.fullmatch(r"[a-z0-9-]{1,40}", conf["key"]),
        CONFIG,
        "key",
        "must be 1 to 40 small letters, digits or hyphens",
    )
    story = conf.get("story")
    need(
        isinstance(story, list) and len(story) == len(books),
        CONFIG,
        "story",
        f"must have one entry for each manuscript ({len(books)})",
    )
    for b, s in enumerate(story):
        at = f"story[{b}]"
        need(isinstance(s, dict), CONFIG, at, "is not an object")
        for k in ("title", "question", "lead"):
            need(text(s.get(k)), CONFIG, f"{at}.{k}", "must be text")
        need(
            num(s.get("start"), counts[b]),
            CONFIG,
            f"{at}.start",
            f"must be a statement's place, 0 to {counts[b] - 1}",
        )
        g = s.get("groups")
        need(
            isinstance(g, list)
            and g
            and all(
                isinstance(x, list)
                and len(x) == 3
                and num(x[0], counts[b])
                and text(x[1])
                and isinstance(x[2], str)
                for x in g
            ),
            CONFIG,
            f"{at}.groups",
            "must list [first statement, title, explanation]",
        )
        need(
            [x[0] for x in g] == sorted({x[0] for x in g}) and g[0][0] == 0,
            CONFIG,
            f"{at}.groups",
            "must begin at statement 0 and go up",
        )
    size = [len(b["claims"]) + len(b["passages"]) for b in books]
    need(
        isinstance(conf.get("tour", []), list)
        and all(
            isinstance(t, list) and len(t) == 2 and num(t[0], len(books)) and num(t[1], size[t[0]])
            for t in conf.get("tour", [])
        ),
        CONFIG,
        "tour",
        "must list [manuscript, statement]",
    )
    for k in ("steps", "notes", "levels", "intro", "pins"):
        need(isinstance(conf.get(k, {}), dict), CONFIG, k, "must be an object")
    for k, name in (
        ("axioms", "axioms.json"),
        ("guides", "guide-index.json"),
        ("bounds", "bounds.json"),
        ("annotations", "annotations.json"),
        ("figures", "figures.json"),
    ):
        if k in conf.get("pins", {}):
            need(
                name in sha and conf["pins"][k] == sha[name],
                CONFIG,
                f"pins.{k}",
                f"is not the SHA-256 of {name} in this version",
            )
    if conf.get("guides"):
        need(
            "guides.js" in sha,
            CONFIG,
            "guides",
            "is true, but this version has no guides.js (script files come only from the project's maintainers)",
        )

    review = conf.get("review", {})
    need(isinstance(review, dict), CONFIG, "review", "must be an object")
    for name, x in review.items():
        at = f"review[{name!r}]"
        need(isinstance(x, dict) and name in {bk["file"] for bk in books}, CONFIG, at, "must describe the review copy of a manuscript in this version")
        need(
            isinstance(x.get("file"), str) and x["file"].endswith(".pdf") and x["file"] in sha and x.get("sha256") == sha[x["file"]],
            CONFIG,
            f"{at}.file",
            "must name a PDF in this version, with its SHA-256",
        )
        need(x.get("source") == sha.get(name), CONFIG, f"{at}.source", f"was made from another text of {name}. Make the review copy again")

    if conf.get("references"):
        need("references.json" in sha, CONFIG, "references", "requires references.json")

        from .references import validate

        def require_reference(ok, field, reason):
            need(ok, "references.json", field, reason)

        references = load("references.json", dict)
        validate(references, books, decls, require_reference)
        if reference_policy:
            reference_policy(references, books, decls, require_reference)

    need(("figures.json" in sha) == ("figures" in conf.get("pins", {})), CONFIG, "pins.figures", "and figures.json come together: run proof-atlas figures")
    if "figures.json" in sha:
        from .figures import check as check_figures

        check_figures(load("figures.json", dict), books, decls, eds, sha, lambda ok, field, why: need(ok, "figures.json", field, why))

    if "occurrenceEvidence" in conf:
        from .occurrence_attachment import verify

        verify(conf, rows, decls)
    if "chainEvidence" in conf:
        from .chain_attachment import check_attachment as check_chains

        check_chains(conf, rows, decls, books)
    if "replayEvidence" in conf:
        from .attachment import check_attachment

        check_attachment(conf, rows, decls)
