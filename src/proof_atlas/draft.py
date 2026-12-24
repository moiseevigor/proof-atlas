"""Generate a private, self-contained selection editor. No source is executed."""

import hashlib
import json
from pathlib import Path
from string import Template

from .manuscript import Manuscript, anchor, book_source, generator
from .frequencies import frequencies
from .orders import tables
from .tracing import instrument
from .local_modules import dependencies, header

EDITOR = Path(__file__).with_name("editor")


EDITOR_FIELDS = set(
    "id title number kind text limit proof excerpt at rests_on formal scope alignment assumptions evidence challenge answer table change_example frequencies frequency_audit standardize order_claim from_records strata explain_weights subsets certify_subsets certify_coverage units pair_index measurement replacement_sensitivity paired_counts missed_detections certify_allocations separation sensitivity reversal change_case".split()
)


def calculations(plan, folder, *, recovering=False):
    """Invert only fields reproduced exactly by the same generator used for annotation."""
    datasets = frequencies(plan, folder, checking=recovering)
    items = {s["id"]: s for s in plan["statements"]}
    generated = {}
    for i, claim in enumerate(plan["statements"]):
        kind, derive = generator(claim, datasets)
        keys = []
        if derive:
            fields, source = derive(claim, items, i)
            if recovering:
                if any(claim.get(k) != v for k, v in fields.items()):
                    raise ValueError(f"Changed {kind} derivation")
            elif fields.keys() & claim.keys():
                raise ValueError(f"Leave generated {kind} fields out of the input plan")
            else:
                claim.update(fields)
            keys.extend(fields)
            generated[claim["id"]] = dict(kind=kind, keys=keys, source=source)
        if "frequencies" in claim:
            keys.append("table")
            generated.setdefault(claim["id"], dict(kind="frequencies", keys=keys))
    if recovering:
        for key, entry in generated.items():
            for field in entry["keys"]:
                del items[key][field]
    return generated, datasets


def check_resume(plan, source, paper, modules, folder):
    """Refuse fields the editor could silently lose."""
    groups = plan["groups"]
    if (
        set(plan) - {"lean_support", "start"} != set(paper)
        or not groups
        or any(len(group) != 3 or type(group[0]) is not int for group in groups)
        or groups[0][0] != 0
        or [g[0] for g in groups] != sorted({g[0] for g in groups})
        or groups[-1][0] >= max(1, len(plan["statements"]))
        or (
            "start" in plan
            and (type(plan["start"]) is not int or not 0 <= plan["start"] < len(plan["statements"]))
        )
        or plan["file"] != paper["file"]
    ):
        raise ValueError("Invalid editor plan, reading groups or opening passage")
    plan = anchor(plan, source)
    indexed = set()
    ids = [s["id"] for s in plan["statements"]]
    if len(set(ids)) != len(ids) or not all(isinstance(i, str) and i for i in ids):
        raise ValueError("Expected distinct claim IDs")

    for s in plan["statements"]:
        s.pop("end")

        if set(s) - EDITOR_FIELDS or any(p == s["id"] or p not in ids for p in s.get("rests_on", [])):
            raise ValueError("Unsupported editor fields or citation")
        if "formal" not in s:
            if "scope" in s or "alignment" in s:
                raise ValueError("Expected linked Lean source")
            continue
        spec = s["formal"]
        lean = modules.get(spec["module"])
        indexed.add(spec["module"])

        if (
            not lean
            or set(spec) != {"module", "sha256", "name", "dependency"}
            or any(spec[k] != lean[k] for k in ("module", "sha256"))
        ):
            raise ValueError("Supply the original --lean-source for this plan")
        spans = []
        for item in s.get("alignment", []):
            if set(item) - {"lean", "meaning", "premises"} or not set(item.get("premises", [])) <= set(
                s.get("rests_on", [])
            ):
                raise ValueError("Unsupported alignment or uncited premise")
            spans.append(item["lean"])
        if spans:
            instrument(lean["text"], spans)
    required = {name for key in indexed for name in modules[key]["imports"]} - indexed
    if plan.get("lean_support", {}) != {name: modules[name]["sha256"] for name in required}:
        raise ValueError("Supply the original imported support modules and their pins")
    generated, _ = calculations(plan, folder)
    for s in plan["statements"]:
        if generated.get(s["id"], {}).get("source") and s["formal"]["module"] in modules:
            raise ValueError("Do not supply generated modules as Lean sources")
    return plan, generated


def read_modules(lean_source):
    paths = lean_source if isinstance(lean_source, (list, tuple)) else [lean_source] if lean_source else []
    sources = {}
    for file in paths:
        path = Path(file)
        if path.stem in sources:
            raise ValueError(f"Duplicate Lean module {path.stem}")
        raw = path.read_bytes()
        if path.suffix != ".lean" or not path.stem.isidentifier() or b"\r" in raw or not raw.strip():
            raise ValueError("Use a nonempty Lean module with LF line endings and a simple filename")
        sources[path.stem] = Manuscript(raw).text
    scopes = dependencies(sources, {})
    return {
        name: dict(
            module=name,
            sha256=hashlib.sha256(text.encode()).hexdigest(),
            text=text,
            direct=header(text)[1],
            imports=sorted(scopes[name] - {name}),
        )
        for name, text in sources.items()
    }


def draft(manuscript, output, *, lean_source=None, resume=None, _archive=None):
    manuscript, output = Path(manuscript), Path(output)
    book_source(manuscript.name)
    source = Manuscript(manuscript.read_bytes())
    if not source.text.strip() or output.suffix != ".html":
        raise ValueError("Supply a nonempty manuscript and a new .html file")
    paper = dict(
        file=manuscript.name,
        sha256=source.sha,
        key="article-" + source.sha[:20],
        name=manuscript.stem,
        question="",
        lead="",
        groups=[[0, "Argument", ""]],
        statements=[],
    )
    modules = read_modules(lean_source)
    generated = {}
    if resume:
        paper, generated = check_resume(
            json.loads(Path(resume).read_bytes()), source, paper, modules, Path(resume).parent
        )
    payload = json.dumps(
        dict(
            paper=paper,
            source=source.text,
            modules=list(modules.values()),
            archive=_archive,
            generated=generated,
            tables=list(tables(source)),
        )
    ).replace("<", r"\u003c")
    page = Template((EDITOR / "index.html").read_text()).substitute(
        data=payload, css=(EDITOR / "editor.css").read_text(), js=(EDITOR / "editor.js").read_text()
    )
    with output.open("x", encoding="utf-8") as file:
        file.write(page)


def redraft(project, output):
    """Recover an annotated edition without executing its archived Lean sources."""
    import tempfile
    from .citations import audit
    from .replay import source_jobs

    project, output = Path(project), Path(output)
    if output.exists():
        raise FileExistsError(output)
    report = audit(project)
    if report["unlisted"]:
        raise ValueError("Unlisted references in the archived index")
    if not (project / "annotations.json").is_file():
        raise ValueError("Redraft requires an annotated manuscript")
    plan = json.loads((project / "annotations.json").read_bytes())
    generated, datasets = calculations(plan, project / "datasets", recovering=True)
    original = plan["file"]
    _, prefix = book_source(original)
    raw = (project / "original" / original if prefix else project / original).read_bytes()
    terms = json.loads((project / "atlas.json").read_bytes())
    sources = {}
    if terms:
        jobs, _ = source_jobs(project, terms)
        for _, term, data, _ in jobs:
            preview = generated.get(term["claim"], {}).get("source")
            if preview is None:
                sources[term["module"]] = data
            elif preview.encode() != data:
                raise ValueError("Generated source differs from the archived module")
    for module in plan.get("lean_support", {}):
        sources[module] = (project / "lean" / (module + ".lean")).read_bytes()
    for claim in plan["statements"]:
        claim.pop("end", None)
    archive = dict(
        index=report["indexes"]["atlas.json"],
        terms=[dict(name=t["name"], module=t["module"], claim=t["claim"], sha=t["sha"]) for t in terms],
        citations=report["citations"],
    )
    with tempfile.TemporaryDirectory(dir=output.parent) as temp:
        folder = Path(temp) / "draft"
        folder.mkdir()
        (folder / original).write_bytes(raw)
        plan_file = folder / "plan.json"
        plan_file.write_text(json.dumps(plan, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        for name, data in datasets.items():
            (folder / name).write_bytes(data)
        files = []
        for name, data in sources.items():
            path = folder / (name + ".lean")
            path.write_bytes(data)
            files.append(path)
        draft(
            folder / original, folder / "editor.html", lean_source=files, resume=plan_file, _archive=archive
        )
        folder.rename(output)
