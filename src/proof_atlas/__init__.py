"""Installable reader. Host applications own project storage and access control."""

from functools import cache
import hashlib
import json
from pathlib import Path

from .sources import project_source
from .contract import CONFIG, CONTRACT, INDEX, MAX_INDEX, check

READER = Path(__file__).parent / "reader"


def origin():
    return dict(
        repo="https://github.com/moiseevigor/se2-reader",
        commit="7583cbbc062dceee0be7bf88fe6206e90d5c3e63",
        folder="se2/pyramid/public",
        baseVersion="ca11668b129e",
        modified=["app.js", "graph.js", "paper.js", "reading-path.js", "coverage.js", "call-inputs.js", "finder.js", "locate.js", "editions.js", "index.html", "inputs.js", "manuscript-reviews.js", "style.css"],
        added=["start.js", "full-article.js", "illustrations.js", "alignment.js", "inferences.js", "argument-map.js", "continuous.js", "correspondence.js", "recursors.js", "proof-flow.js", "standard-arithmetic.js", "article-evidence.js", "bindings.js", "judgments.js", "citation-links.js", "record-links.js", "rate-trace.js", "reversal.js", "premise-reviews.js", "possible-change.js", "subsets.js", "detections.js", "rounding.js", "figure.js"],
    )


@cache
def template():
    spec = json.loads((READER / "template.json").read_text())
    files = {
        name: hashlib.sha256((READER / "public" / name).read_bytes()).hexdigest()
        for name in sorted(spec["files"])
    }
    version = hashlib.sha256(json.dumps(files, sort_keys=True).encode()).hexdigest()[:12]
    return {**spec, **origin(), "files": files, "version": version}


def uses(man):
    return bool(man) and man.get("contract") == CONTRACT


def read(rel):
    if rel in FILES:
        return (READER / "public" / rel).read_bytes()
    return None


FILES = frozenset(json.loads((READER / "template.json").read_text())["files"])


def about():
    return dict(version=template()["version"], **origin())


def export_reader(output):
    """Materialize the installed reader in Bistro's template directory format."""
    directory = Path(output)
    manifest = template()
    directory.mkdir(parents=True)
    for name, pin in manifest["files"].items():
        raw = read(name)
        if hashlib.sha256(raw).hexdigest() != pin:
            raise ValueError(f"Reader asset changed during export: {name}")
        path = directory / "files" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    (directory / "template.json").write_text(json.dumps(manifest, indent=1, sort_keys=True) + "\n")
    for notice in ("LICENSE", "NOTICE.md"):
        (directory / notice).write_bytes((READER / notice).read_bytes())
    return manifest["version"]
