"""One review context per manuscript statement, linked declaration and hypothesis route."""

from collections import defaultdict
import json
from pathlib import Path
import tempfile

from .premises import evidence, reviewed
from .reading_guides import attached_guide, reading_guide
from .project import build


def inventory(project, files=(), report_file=None, guide=None):
    books, terms, report, digest, prefix = evidence(project, report_file)
    checked = reviewed(project, files, books, terms, report, digest, prefix)
    config = json.loads((Path(project) / "atlas.config.json").read_bytes())
    notes = attached_guide(config.get("replayEvidence", {}))
    if guide is not None:
        if notes is not None:
            raise ValueError("Use the attached guide or repack with a replacement")
        notes = json.loads(Path(guide).read_bytes())
        if notes is None:
            raise ValueError("Missing guide")
    guides = reading_guide(notes, project, books, terms, report, digest, prefix) if notes is not None else {}
    groups = defaultdict(list)
    for group in checked["selections"]:
        groups[group["book"], group["claim"], group["termIndex"], group["route"]].append(group)
    rows = []
    articles = []
    positions = defaultdict(list)
    for b, book in enumerate(books):
        items = book["claims"] + book["passages"]
        articles.append(
            dict(file=book["file"], statements=len(items), unlinked=sum(not x["ids"] for x in items))
        )
        for c, item in enumerate(items):
            for i in dict.fromkeys(item["ids"]):
                for input_ in report["results"][i]["inputs"]:
                    if input_["instance"] or not input_["proposition"]:
                        continue
                    route = input_["route"]
                    positions[i, route].append(len(rows))
                    selections = groups.pop((b, c, i, route), [])
                    excerpts = [s for s in selections if s["passage"] >= 0]
                    rows.append(
                        dict(
                            book=b,
                            claim=c,
                            number=item["number"],
                            title=item["title"],
                            id=i,
                            declaration=terms[i]["name"],
                            route=route,
                            domain=input_["display"],
                            branch=input_["branch"],
                            proposed=[ref["title"] for ref in input_["premises"]],
                            guide=guides.get((b, c, i, route)),
                            selections=selections,
                            different_excerpts=len(excerpts) > 1,
                            missing_search=len(excerpts) < len(selections),
                            disagreement=any(s["disagreement"] for s in selections),
                        )
                    )
    if groups:
        raise ValueError("Review does not belong to a reported hypothesis")
    for siblings in positions.values():
        for index in siblings:
            rows[index]["placements"] = siblings
    counts = dict(
        guided=len(guides),
        guided_inputs=len({(i, route) for _, _, i, route in guides}),
        guided_ranges=len(
            {(b, g["passage"], g["start"], g["end"]) for (b, _, _, _), g in guides.items()}
        ),
        guided_elsewhere=sum(c != g["passage"] for (_, c, _, _), g in guides.items()),
        placements=len(rows),
        distinct_inputs=len(positions),
        repeated_inputs=sum(len(group) > 1 for group in positions.values()),
        unreviewed=sum(not r["selections"] for r in rows),
        without_proposal=sum(not r["proposed"] for r in rows),
        different_excerpts=sum(r["different_excerpts"] for r in rows),
        missing_search=sum(r["missing_search"] for r in rows),
        disagreement=sum(r["disagreement"] for r in rows),
    )
    return dict(report=digest, articles=articles, counts=counts, skipped=checked["skipped"], rows=rows)


def premise_map(project, files=(), report_file=None, site=None, guide=None):
    project = Path(project).resolve()
    if site is None:
        return inventory(project, files, report_file, guide)
    site = Path(site).resolve()
    if site.exists() or project in site.parents:
        raise ValueError("Use a fresh destination outside the project")
    site.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=site.parent) as tmp:
        staged = Path(tmp) / "site"
        # Use the same frozen report for the map and its reader.
        if report_file is not None:
            raw = Path(report_file).read_bytes()
            report_file = Path(tmp) / "replay.json"
            report_file.write_bytes(raw)
        build(project, staged / "reader", report=report_file)
        result = inventory(staged / "reader", files, report_file, guide)
        assets = Path(__file__).with_name("study")
        page = (assets / "premises.html").read_text()
        data = json.dumps(result, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
        page = page.replace("/*STYLE*/", (assets / "premises.css").read_text()).replace(
            "/*SCRIPT*/", (assets / "premises.js").read_text()
        )
        (staged / "index.html").write_text(page.replace("/*DATA*/", data))
        staged.rename(site)
        return result
