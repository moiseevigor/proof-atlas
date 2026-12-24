"""A separate reader and a common, closed-book assessment for paired allocations."""

import json
from pathlib import Path

from . import FILES, READER, study, gauges, habitats, overlap_study, menu_study, window_study, ceiling_study, rounding_study
from .reading_guides import attached_guide
from .bounds import number, decimal
from .project import validate
from .replay import canonical, sha
from .study import require

MODES = ("reference", "walkthrough")


def plan_from_records(spec):
    if spec["protocol"] == rounding_study.PROTOCOL:
        return rounding_study.prepare(spec)
    if spec["protocol"] == ceiling_study.PROTOCOL:
        return ceiling_study.prepare(spec)
    if spec["protocol"] == window_study.PROTOCOL:
        return window_study.prepare(spec)
    if spec["protocol"] == menu_study.PROTOCOL:
        return menu_study.prepare(spec)
    if spec["protocol"] == overlap_study.PROTOCOL:
        return overlap_study.prepare(spec)
    if spec["protocol"] == habitats.PROTOCOL:
        return habitats.prepare(spec)
    if spec["protocol"] == gauges.PROTOCOL:
        return gauges.prepare(spec)
    require(spec["protocol"] == "separate-reading/1", "Unknown assessment protocol")
    records = spec["records"]
    names = [r["name"] for r in records]
    require(len(names) >= 2 and len(set(names)) == len(names), "Duplicate or missing calibration record")
    tasks = []
    for run in spec["runs"]:
        i = names.index(run["record"])
        record = records[i]
        r, d = number(record["r"]), number(record["d"])
        require(min(r, d) >= 0, "Negative error bound")
        low = number(run["before"]) - number(run["after"]) - min(2 * r, d)
        claim = (
            f'{run["record"]} reads {run["before"]} L before and {run["after"]} L after. '
            f'The true loss must be at least {run["threshold"]} L.'
        )
        require(run["rubric"].strip(), "Missing assessment rubric")
        tasks.append(
            dict(
                claim=claim,
                expected="supported" if low >= number(run["threshold"]) else "unsupported",
                citations=[i],
                quantity=dict(prompt="Smallest possible loss (L)", value=decimal(low)),
                rubric=run["rubric"],
            )
        )
    require(sorted(t["citations"][0] for t in tasks) == list(range(len(names))), "Use every record once")
    return dict(spec, tasks=tasks)


def materials(project, plan, modes, folder, *, write=False):
    """Bind both reading sites to the assessment. Never embed the reading site in the test."""
    require(set(modes) == set(MODES), "Use reference and walkthrough for separate reading")
    root = Path(project)
    rows = validate(root, packets=True)
    files = {}
    for row in rows:
        raw = (root / row["path"]).read_bytes()
        require(sha(raw) == row["sha256"], "Reading project changed")
        files[row["path"]] = raw
    paired = plan["protocol"] == gauges.PROTOCOL
    if plan["protocol"] == rounding_study.PROTOCOL:
        editions = rounding_study.editions(files, (READER / "public/index.html").read_bytes())
        passages = plan["logs"]
    elif plan["protocol"] == ceiling_study.PROTOCOL:
        editions = ceiling_study.editions(files, plan)
        passages = plan["logs"]
    elif plan["protocol"] == window_study.PROTOCOL:
        editions = window_study.editions(files, (READER / "public/index.html").read_bytes())
        passages = plan["logs"]
    elif plan["protocol"] == menu_study.PROTOCOL:
        editions = menu_study.editions(files)
        passages = plan["logs"]
    elif plan["protocol"] == overlap_study.PROTOCOL:
        editions = overlap_study.editions(files, (READER / "public/index.html").read_bytes())
        passages = plan["logs"]
    elif plan["protocol"] == habitats.PROTOCOL:
        editions = habitats.editions(files)
        passages = habitats.passages(plan["runs"])
    else:
        config = json.loads(files["atlas.config.json"])
        ev = config.get("replayEvidence", {})
        guide = attached_guide(ev)
        section = "applications" if paired else "steps"
        require(
            guide and guide.get(section) and ev["guide_sha256"] == plan["guide_sha256"],
            "Wrong worked edition",
        )
        base = canonical({**guide, section: []})
        ev.update(guide=base.decode(), guide_sha256=sha(base))
        editions = {"walkthrough": files, "reference": {**files, "atlas.config.json": canonical(config)}}
        passages = (
            gauges.passages(plan["records"])
            if paired
            else [
                dict(
                    quote=f'{r["name"]} · Each error has magnitude at most {r["r"]} L. The two errors differ by at most {r["d"]} L.'
                )
                for r in plan["records"]
            ]
        )
    data = dict(
        mode="assessment",
        title=plan["title"],
        context=plan["context"],
        passages=passages,
        questions=[t["claim"] for t in plan["tasks"]],
        formal=[],
        quantities=[t["quantity"]["prompt"] for t in plan["tasks"]],
    )
    if paired or plan["protocol"] in (
        overlap_study.PROTOCOL,
        menu_study.PROTOCOL,
        window_study.PROTOCOL,
        ceiling_study.PROTOCOL,
        rounding_study.PROTOCOL,
    ):
        data["multiple"] = True
    reader = {name: (READER / "public" / name).read_bytes() for name in FILES}
    pages = {}
    for mode in modes:
        files = {**reader, **editions[mode]}
        dest = folder / "reading" / mode
        if write:
            for name, raw in files.items():
                path = dest / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(raw)
        saved = {p.relative_to(dest).as_posix(): sha(p.read_bytes()) for p in dest.rglob("*") if p.is_file()}
        require(saved == {k: sha(v) for k, v in files.items()}, "Assigned reading site changed")
        pages[mode] = dict(data, study=study.digest([mode, saved, study.render(data), plan]))
    return pages
