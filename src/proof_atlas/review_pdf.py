"""A review copy of each article as a PDF: ideas, article and Lean side by side."""

import hashlib
import json
import re
import runpy
import shutil
import subprocess
import tempfile
from pathlib import Path
from types import SimpleNamespace

from . import CONFIG


def latex(edition, book=0, *, link="", lean=None, folder=None):
    """The LaTeX of one article's review copy, and what it holds."""
    options = SimpleNamespace(
        edition=Path(edition), book=book, link=link, lean=lean and Path(lean), folder=folder and Path(folder)
    )
    sheet = runpy.run_module("proof_atlas.review_sheet", init_globals={"o": options})
    return sheet["document"], sheet["counts"]


def inputs(edition):
    """Fingerprint the editorial and formal inputs, independent of the output PDF."""
    root = Path(edition)
    config = json.loads((root / CONFIG).read_bytes())
    files = [root / n for n in ("atlas.json", "books.json", "references.json")]
    files += sorted((root / "lean").glob("*.lean"))
    from .correspondence import digest
    return digest([hashlib.sha256(Path(__file__).with_name("review_sheet.py").read_bytes()).hexdigest(),
                   hashlib.sha256(Path(__file__).with_name("review_sheet.tex").read_bytes()).hexdigest(),
                   {k: config.get(k) for k in ("levels", "steps", "story")},
                   [(str(f.relative_to(root)), hashlib.sha256(f.read_bytes()).hexdigest())
                    for f in files if f.exists()]])


def typeset(source, output):
    """Tectonic fetches the fonts and packages it needs. The article cannot run commands."""
    if not shutil.which("tectonic"):
        raise ValueError("Tectonic is needed to make the PDF (https://tectonic-typesetting.github.io). --tex writes the LaTeX alone.")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "review.tex"
        markers = {}
        rendered = []
        for n, line in enumerate(source.splitlines(), 1):
            if line.startswith("% Atlas "):
                markers[str(n)] = line[2:]
                line = rf"\typeout{{AtlasEntry-{n}}}" + line
            rendered.append(line)
        path.write_text("\n".join(rendered) + "\n", encoding="utf-8")
        done = subprocess.run(
            ["tectonic", "--untrusted", "--keep-logs", str(path)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace"
        )
        if done.returncode:
            lines = [ln for ln in done.stdout.splitlines() if ln.startswith("error")]
            retained = Path(output).with_suffix(".tex")
            retained.write_text(source, encoding="utf-8")
            match = re.search(r"review\.tex:(\d+)", done.stdout)
            context = source.splitlines()[:int(match[1])] if match else []
            hint = next((line[2:] for line in reversed(context) if line.startswith("% Atlas ")), "")
            log = path.with_suffix(".log")
            if log.is_file():
                progress = re.findall(r"AtlasEntry-(\d+)", log.read_text(errors="replace"))
                if progress and (not hint or "File ended while scanning" in done.stdout):
                    hint = markers.get(progress[-1], hint)
            raise ValueError(f"LaTeX failed: {hint or 'see Atlas markers'} ({retained})\n" +
                             "\n".join(lines[:5] or done.stdout.splitlines()[-5:]))
        shutil.copyfile(path.with_suffix(".pdf"), output)
        log = path.with_suffix(".log").read_text(encoding="utf-8", errors="replace")
    return {"missing_glyphs": log.count("Missing character:"), "undefined_references": len(re.findall(r"(?:Reference|Citation) `[^']*' on page \S+ undefined", log))}


def write(edition, output, *, books=None, link="", lean=None, folder=None, tex=False):
    """One file per article in a new folder. Returns [(article, file, counts)]."""
    edition, output = Path(edition), Path(output)
    if edition.resolve() in output.resolve().parents:
        raise ValueError("Keep the review copies outside the edition. --add puts them in.")
    articles, made = json.loads((edition / "books.json").read_bytes()), []
    if any(not 0 <= b < len(articles) for b in books or ()):
        raise ValueError(f"The edition has {len(articles)} articles, counted from 0")
    pin = inputs(edition)
    ready = [(b, *latex(edition, b, link=link, lean=lean, folder=folder)) for b in books or range(len(articles))]
    output.mkdir(parents=True)
    for b, source, counts in ready:
        name = articles[b]["file"]
        target = output / (Path(name).stem + "-review" + (".tex" if tex else ".pdf"))
        if tex:
            target.write_text(source, encoding="utf-8")
        else:
            counts.update(typeset(source, target))
            counts.update(inputs=pin, pdf=hashlib.sha256(target.read_bytes()).hexdigest())
        made.append((name, target, counts))
    return made


def add(edition, made):
    """Put finished review copies into the edition, tied to the exact article they were made from."""
    edition = Path(edition)
    raw = (edition / CONFIG).read_text(encoding="utf-8")
    config, books = json.loads(raw), json.loads((edition / "books.json").read_bytes())
    if "replayEvidence" in config or "chainEvidence" in config:
        raise ValueError("Add the review copies before attaching a report: the report is tied to the settings.")
    pins = {book["file"]: book["sha"] for book in books}
    pin = inputs(edition)
    for name, source, receipt in made:
        if receipt.get("inputs") != pin or receipt.get("pdf") != hashlib.sha256(source.read_bytes()).hexdigest():
            raise ValueError("Stale or unbound review copy. Rebuild with review-pdf --add.")
        target = edition / "review" / source.name
        target.parent.mkdir(exist_ok=True)
        shutil.copyfile(source, target)
        config.setdefault("review", {})[name] = {
            "file": target.relative_to(edition).as_posix(),
            "sha256": hashlib.sha256(target.read_bytes()).hexdigest(),
            "source": pins[name],
            "inputs": pin,
        }
    (edition / CONFIG).write_text(
        json.dumps(config, ensure_ascii=False, indent=1 if "\n" in raw.strip() else None) + "\n", encoding="utf-8"
    )
