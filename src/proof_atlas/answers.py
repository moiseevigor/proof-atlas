"""Portable answers to exact partial grid selections. Replay is always explicit."""

from . import rules
from .replay import canonical, sha


def selection(request):
    return {k: request[k] for k in ("grid", "known", "required")}


def find(guide, request):
    key = canonical(selection(request))
    return next((a for a in guide.get("answers", []) if canonical(a["selection"]) == key), None)


def entry(grid, request, custom, title, explanation, statement, axioms):
    from .resolve_grid import resolve, proof

    query = selection(request)
    result = resolve(grid, query)
    rule = rules.rule(grid, query, result)
    if not all(isinstance(s, str) and s.strip() for s in (title, explanation, statement)):
        raise ValueError("An answer requires a title, explanation and Lean statement")
    if not isinstance(axioms, list) or any(
        a not in ("propext", "Quot.sound", "Classical.choice") for a in axioms
    ):
        raise ValueError("Unexpected answer axioms")
    if custom is not None and not isinstance(custom, str):
        raise ValueError("Expected a Lean proof term")
    if rule["status"] == "open" and custom is None:
        raise ValueError("Open questions need a proof before attachment")
    script = proof(grid, query, result) + rules.source(grid, query, rule, custom)
    data = dict(
        selection=query,
        title=title,
        explanation=explanation,
        custom=custom,
        statement=statement,
        axioms=axioms,
        status="proved" if custom else rule["status"],
        source=script,
        sha256=sha(script.encode()),
    )
    return dict(data, digest=sha(canonical(data)))


def validate(guide):
    items = guide["answers"]
    if "grid" not in guide or not isinstance(items, list) or not 1 <= len(items) <= 32:
        raise ValueError("Expected a grid and 1 to 32 attached answers")
    seen = set()
    for a in items:
        expected = entry(
            guide["grid"],
            a["selection"],
            a["custom"],
            a["title"],
            a["explanation"],
            a["statement"],
            a["axioms"],
        )
        key = canonical(expected["selection"])
        if key in seen or canonical(a) != canonical(expected):
            raise ValueError("Duplicate or mismatched answer")
        seen.add(key)
