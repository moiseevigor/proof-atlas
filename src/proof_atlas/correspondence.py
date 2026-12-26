"""Edition-bound editorial links. Only the compiled type is machine-derived."""
import gzip
import hashlib
import json
import re
from collections import Counter
from datetime import date
from pathlib import Path

RELATIONS = ("statement", "part", "ingredient", "none")


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def type_hash(packet):
    """Hash the reachable type DAG independently of node numbering and proof sharing."""
    pending = [packet["type"]]
    reachable = set()
    while pending:
        i = pending.pop()
        if i not in reachable:
            reachable.add(i)
            pending.extend(packet["children"][i])
    hashes = {}
    for i in sorted(reachable):
        hashes[i] = digest([packet["kind"][i], packet["payloads"][i],
                            [hashes[j] for j in packet["children"][i]]])
    return hashes[packet["type"]]


def fingerprint(edge):
    return digest({k: v for k, v in edge.items() if k not in ("review", "term", "fingerprint", "spot")})


def strongest(edges, clause=None):
    levels = []
    for r in edges:
        if r["typeHash"] != r.get("scopeTypeHash"):
            continue
        level = r["relation"]
        if clause is None and r.get("clauses") and level == "statement":
            level = "part"
        if clause is None or clause in r.get("clauses", []):
            levels.append(level)
    return min(levels, key=RELATIONS.index, default="none")


def checked_review(r, edition):
    review = r.get("review")
    if not review:
        return "unreviewed"
    if review["edition"] != edition or review["fingerprint"] != fingerprint(r):
        return "stale"
    return review["verdict"]


def report(book):
    """Report primary relation once per claim, and separately count all links."""
    rows, totals, reverse = {}, Counter(dict.fromkeys((*RELATIONS, "links", "conditional", "conditionsUnknown", "missingRange"), 0)), {}
    edition = book.get("edition", book["sha"])
    for x in book["claims"]:
        edges = x["correspondences"]
        relation = strongest(edges)
        totals[relation] += 1
        clauses = {k: strongest(edges, k) for k in x.get("clauses", {})}
        totals["clauses"] += len(clauses)
        totals["linkedClauses"] += sum(v != "none" for v in clauses.values())
        target = x.get("target")
        unmet = bool(target and RELATIONS.index(relation) > RELATIONS.index(target["relation"]))
        totals["selected"] += bool(target)
        totals["frontier"] += unmet
        counts = Counter()
        for r in edges:
            counts[r["relation"]] += 1
            totals["links"] += 1
            totals["missingRange"] += not r.get("first")
            totals["typeChanged"] += bool(r.get("scopeTypeHash") and r["typeHash"] != r["scopeTypeHash"])
            totals["unpinned"] += not r.get("scopeTypeHash")
            totals["conditional"] += bool(r.get("assumptions"))
            totals["conditionsUnknown"] += "assumptions" not in r
            totals["reviews:" + checked_review(r, edition)] += 1
            reverse.setdefault(r["name"], []).append(x["id"])
        rows[x["id"]] = dict(relation=relation, counts=dict(counts), target=target, unmet=unmet,
                             clauses=clauses, links=edges, cites=[book["claims"][int(i)]["id"] for i in x.get("cites", {})])
    for key, row in rows.items():
        seen, todo = {key}, list(row["cites"])
        while todo:
            dep = todo.pop()
            if dep not in seen:
                seen.add(dep)
                todo.extend(rows[dep]["cites"])
        row["gaps"] = sorted(i for i in seen - {key} if rows[i]["relation"] != "statement")
    return dict(article=book["file"], edition=edition, source=book["sha"], totals=dict(totals), statements=rows, theorems=reverse)


def changes(old, new):
    before, after = old["statements"], new["statements"]
    return {i: [before.get(i, {}).get("relation"), after.get(i, {}).get("relation")]
            for i in sorted(before.keys() | after.keys()) if before.get(i) != after.get(i)
            and before.get(i, {}).get("relation") != after.get(i, {}).get("relation")}


def validate(root, books, terms):
    hashes = {}
    for book in books:
        if "coverage" not in book and not any("correspondences" in x for x in book["claims"]):
            continue
        lines = (Path(root) / book["file"]).read_text().splitlines() if root is not None else None
        for x in book["claims"]:
            def need(ok, what):
                if not ok:
                    raise ValueError(f"{book['file']} {x['id']}: invalid correspondence {what}")
            edges = x.get("correspondences")
            need(isinstance(edges, list) and [r["term"] for r in edges] == x["ids"], "index")
            need(all(0 <= int(k) < len(book["claims"]) for k in x.get("cites", {})), "statement citation")
            if "target" in x:
                t = x["target"]
                need(t["relation"] in RELATIONS[:3] and type(t["priority"]) is int and t["priority"] > 0
                     and isinstance(t["note"], str), "target")
            for key, span in x.get("clauses", {}).items():
                a, b = span
                need(key and type(a) is int and type(b) is int and x["line"] <= a <= b <= x["end"], "clause span")
            for r in edges:
                i = r["term"]
                need(r["label"] == x["id"] and terms[i]["name"] == r["name"], "owner")
                need(r["relation"] in RELATIONS[:3] and r["scope"].strip() and r["title"].strip(), "text")
                for field in ("assumptions", "clauses", "alternatives"):
                    values = r.get(field, [])
                    need(isinstance(values, list) and all(isinstance(v, str) and v.strip() for v in values), field)
                need(set(r.get("clauses", [])) <= x.get("clauses", {}).keys(), "clause")
                need(set(r.get("alternatives", [])) <= {c["id"] for c in book["claims"]} - {x["id"]}, "alternative")
                need(re.fullmatch("[0-9a-f]{64}", r["typeHash"]) and
                     (r.get("scopeTypeHash") is None or re.fullmatch("[0-9a-f]{64}", r["scopeTypeHash"])), "digest")
                if root is not None and i not in hashes:
                    with gzip.open(Path(root) / f"terms/{i}.gz") as f:
                        hashes[i] = type_hash(json.load(f))
                need((root is None or hashes[i] == r["typeHash"]) and r["fingerprint"] == fingerprint(r), "type or fingerprint")
                a, b = r.get("first"), r.get("last")
                if a is not None or b is not None:
                    need(type(a) is int and type(b) is int and any(lo <= a <= b <= hi for lo, hi in
                         [[x["line"], x["end"]], *x.get("proofs", [])]), "range")
                    need(isinstance(r["quote"], str) and (lines is None or
                         (b <= len(lines) and r["quote"] == "\n".join(lines[a-1:b]))), "quote")
                else:
                    need("quote" not in r, "unanchored quote")
                if "review" in r:
                    review = r["review"]
                    need(review["reviewer"].strip() and review["verdict"] in ("agree", "dispute", "uncertain")
                         and review["edition"] and re.fullmatch("[0-9a-f]{64}", review["fingerprint"]), "review")
                    date.fromisoformat(review["date"])
        if "coverage" in book:
            need(book["coverage"] == report(book)["totals"] and
                 all(type(v) is int for v in book["coverage"].values()), "totals")
