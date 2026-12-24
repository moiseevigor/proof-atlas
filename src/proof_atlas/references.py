"""Structural checks for the optional outside facts index."""

import re


def validate(data, books, terms, need):
    def identifier(value):
        return isinstance(value, str) and re.fullmatch(r"[\w.-]{1,78}", value)

    def text(value, limit):
        return isinstance(value, str) and value.strip() and len(value) <= limit

    def index(value, length):
        return type(value) is int and 0 <= value < length

    works, facts = data.get("works"), data.get("facts")
    need(isinstance(works, dict) and len(works) <= 500, "works", "must list at most 500 works by key")
    need(isinstance(facts, list) and len(facts) <= 1000, "facts", "must list at most 1000 facts")
    for key, work in works.items():
        field = f"works[{key!r}]"
        need(
            identifier(key)
            and isinstance(work, dict)
            and index(work.get("year"), 3000)
            and all(text(work.get(k), 500) for k in ("authors", "title", "venue")),
            field,
            "must identify a work, authors, venue and year",
        )
        url = work.get("url")
        if url is not None:
            need(
                text(url, 500) and re.fullmatch(r"""https?://[^\s"'< >]+""", url),
                field + ".url",
                "must be a web address",
            )
    ids = set()
    sizes = [len(b["claims"]) + len(b["passages"]) for b in books]
    for n, fact in enumerate(facts):
        field = f"facts[{n}]"
        need(
            isinstance(fact, dict) and identifier(fact.get("id")) and fact["id"] not in ids,
            field + ".id",
            "must be unique and use a valid identifier",
        )
        ids.add(fact["id"])
        need(fact.get("kind") in ("source", "library"), field + ".kind", "must be source or library")
        for key in ("title", "says", "read", "note"):
            need(
                fact.get(key) is None or text(fact[key], 1500),
                field + "." + key,
                "must contain 1 to 1500 characters",
            )
        uses = fact.get("uses")
        need(
            isinstance(uses, list) and 1 <= len(uses) <= 5000 and all(isinstance(u, dict) for u in uses),
            field + ".uses",
            "must have 1 to 5000 uses",
        )
        if fact["kind"] == "library":
            need(fact.get("title"), field + ".title", "must name the library theorem")
            for use in uses:
                names = use.get("names")
                need(
                    index(use.get("term"), len(terms))
                    and isinstance(names, list)
                    and all(text(name, 300) for name in names),
                    field + ".uses",
                    "must hold term and names",
                )
            continue
        need(
            isinstance(fact.get("work"), str)
            and fact["work"] in works
            and isinstance(fact.get("place"), str)
            and len(fact["place"]) <= 200,
            field,
            "must name a work and place",
        )
        need(
            not fact.get("says") or fact.get("read"),
            field + ".read",
            "must say where the restatement was read",
        )
        for use in uses:
            b = use.get("book")
            need(
                index(b, len(books))
                and index(use.get("claim"), sizes[b])
                and use.get("part") in ("statement", "proof")
                and index(use.get("line"), 10**7)
                and isinstance(use.get("quote"), str)
                and len(use["quote"]) <= 20000,
                field + ".uses",
                "must hold book, claim, part, line and quote",
            )
