"""Issue a fragment for one checked reading view and optionally one Lean occurrence."""

import hashlib
import json
from pathlib import Path
from urllib.parse import urlencode

from .context import inspect_route
from .project import validate


def citation_link(project, book, claim, *, index=None, route=None):
    """Use a resolved edition directory and zero-based indexes, as in the reader."""
    root = Path(project)
    rows = {r["path"]: r["sha256"] for r in validate(root)}
    books = json.loads((root / "books.json").read_bytes())
    if type(book) is not int or not 0 <= book < len(books):
        raise ValueError("Unknown manuscript")
    claims = books[book]["claims"]
    if type(claim) is not int or not 0 <= claim < len(claims) or claims[claim]["kind"] == "passage":
        raise ValueError("Select an indexed reading view")
    item = claims[claim]
    if index is not None:
        if type(index) is not int or index not in item["ids"]:
            raise ValueError("Declaration is not linked to this claim")
        route = "type" if route is None else route
        inspect_route(root, index, route)
    elif route is not None:
        raise ValueError("Supply the declaration index with the route")
    return _fragment(rows, book, claim, index, route, support=support_pin(root, rows))


def binds_support(plan):
    return bool(plan.get("lean_support")) or any("frequencies" in item for item in plan["statements"])


def support_pin(root, rows):
    if "annotations.json" in rows:
        plan = json.loads((root / "annotations.json").read_bytes())
        if binds_support(plan):
            return rows["annotations.json"]
    return None


def _fragment(rows, book, claim, index=None, route=None, *, support=None):
    """Format coordinates already checked against a specific edition."""
    args = dict(book=book, claim=claim, mode="article")
    if index is not None:
        args.update(mode="lean", id=index, view="tree", route=route)
    parts = [
        "atlas-citation/1",
        rows["books.json"],
        rows["atlas.json"],
        rows[f"read/{book}-{claim}.html"],
        book,
        claim,
        index,
        route,
    ]
    if support:
        parts[0] = "atlas-citation/2"
        parts.append(support)
    raw = json.dumps(parts, separators=(",", ":")).encode()
    args["anchor"] = hashlib.sha256(raw).hexdigest()
    return "#" + urlencode(args)
