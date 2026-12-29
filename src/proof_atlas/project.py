"""Work with trusted project directories or an existing combined static edition."""

import gzip
import hashlib
import json
import shutil
import zipfile
from pathlib import Path

from . import CONFIG, FILES, READER, check

from .tracing import PORTS, source_routes


def constant_at(packet, route):
    root, *steps = route.split("/")
    if root not in ("type", "value"):
        raise ValueError
    node = packet[root]
    for field in [*steps, None]:
        if type(node) is not int or node < 0:
            raise ValueError
        kind = packet["kind"][node]
        if type(kind) is not int or not 0 <= kind < len(PORTS):
            raise ValueError
        if field is None:
            if kind != 4:
                raise ValueError
            return packet["payloads"][node]["name"]
        node = packet["children"][node][PORTS[kind].index(field)]


def verify_packet(path, term, terms):
    raw = gzip.decompress(path.read_bytes())
    if hashlib.sha256(raw).hexdigest() != term["sha"]:
        raise ValueError(f"{path}: packet digest mismatch")
    packet = json.loads(raw)
    if "trace" in packet:
        source_routes(packet)
    try:
        if packet["name"] != term["name"] or constant_at(packet, term["path"]) != term["dep"]:
            raise ValueError
        for root in ("type", "value"):
            for target, suffix in term["links"][root].items():
                if constant_at(packet, root + suffix) != terms[int(target)]["name"]:
                    raise ValueError
    except (KeyError, IndexError, TypeError, ValueError) as error:
        raise ValueError(f"{path}: saved declaration or dependency route mismatch") from error
    return packet


def validate(directory, *, packets=False, refreshing_review=False):
    """Return the project manifest. Embedded copies of reader files never win."""
    root = Path(directory)
    if not (root / "atlas.config.json").is_file():
        raise ValueError(f"{root}: missing atlas.config.json. Select a ProofAtlas/2 data folder.")
    rows = []
    for path in sorted(root.rglob("*")):
        name = path.relative_to(root).as_posix()
        if path.is_symlink():
            raise ValueError(f"Symlink in project: {name}")
        if path.is_dir() or name in FILES or any(part.startswith(".") for part in Path(name).parts):
            continue
        if not path.is_file() or "\\" in name:
            raise ValueError(f"Invalid project file: {name}")
        rows.append({"path": name, "sha256": hashlib.sha256(path.read_bytes()).hexdigest()})
    # Bistro adds this envelope on export and removes it before re-ingestion.
    if (root / "bistro-manifest.json").is_file():
        envelope = json.loads((root / "bistro-manifest.json").read_bytes())
        if (
            isinstance(envelope, dict)
            and envelope.get("schema") == "bistro-assets/1"
            and envelope.get("contract") == "ProofAtlas/2"
        ):
            rows = [r for r in rows if r["path"] != "bistro-manifest.json"]
            expected = [{k: r[k] for k in ("path", "sha256")} for r in envelope["files"]]
            if sorted(rows, key=lambda r: r["path"]) != sorted(expected, key=lambda r: r["path"]):
                raise ValueError("Bistro manifest differs from project files")
    check(rows, lambda rel: (root / rel).read_bytes())
    from .manuscript import check_quotes, check_annotations

    config = json.loads((root / CONFIG).read_bytes())
    pins = config.get("pins", {})
    attached = "replayEvidence" in config
    bounds = "bounds" in pins
    annotations = "annotations" in pins
    if not annotations and (root / "annotations.json").is_file():
        raise ValueError("Missing annotations pin")
    terms = json.loads((root / "atlas.json").read_bytes())
    books = json.loads((root / "books.json").read_bytes())
    from . import correspondence
    correspondence.validate(root, books, terms)
    if config.get("review") and not refreshing_review:
        from .review_pdf import inputs
        pin = inputs(root)
        for copy in config["review"].values():
            if copy.get("inputs") != pin and ("inputs" in copy or any("coverage" in b for b in books)):
                raise ValueError("Stale or unbound review PDF. Regenerate it with review-pdf --add.")
    sources = check_quotes(books, terms, root)
    if not bounds and (root / "bounds.json").is_file():
        raise ValueError("Missing bounds pin")
    if packets or bounds or annotations or attached:
        for i, term in enumerate(terms):
            verify_packet(root / f"terms/{i}.gz", term, terms)
    if annotations:
        check_annotations(root, sources, books, terms)
    if bounds:
        from .bounds import check_edition

        check_edition(
            root,
            json.loads((root / "bounds.json").read_bytes()),
            terms,
            books[0],
        )
    if packets and "figures" in pins:
        from .figures import routes

        routes(root, json.loads((root / "figures.json").read_bytes()), terms, verify_packet)
    if "occurrenceEvidence" in config:
        from .occurrence_attachment import verify

        verify(config, rows, terms, root)
    if "chainEvidence" in config:
        from .chain_attachment import check_packets

        check_packets(root, config, terms, books)
    if attached:
        from .attachment import unpack
        from .replay import checked_report

        original, _, report = unpack(config, rows)
        checked_report(root, original, report)
        from .reading_guides import attached_guide, check_guide

        guide = attached_guide(config["replayEvidence"])
        if guide is not None:
            check_guide(root, config, report, guide)
    return rows


def build(directory, output, *, report=None, guide=None, judgments=()):
    output = Path(output)
    if Path(directory).resolve() in output.resolve().parents:
        raise ValueError("Keep the generated site outside the data folder")
    rows = validate(directory, packets=report is not None or guide is not None)
    settings = None
    if guide is not None or (
        report is not None
        and (judgments or "occurrenceEvidence" in json.loads((Path(directory) / CONFIG).read_bytes()))
    ):
        from .attachment import attach

        settings = attach(Path(directory), rows, report, guide)
    elif report is not None:
        from .replay import checked_report, sha, canonical

        config = json.loads((Path(directory) / CONFIG).read_bytes())
        if "replayEvidence" in config:
            raise ValueError("This archive already carries a replay. Use pack --report to replace it.")
        evidence = checked_report(Path(directory), rows, json.loads(Path(report).read_bytes()))
        index_hash = next(row["sha256"] for row in rows if row["path"] == "atlas.json")
        data = canonical(evidence).replace(b"<", b"\\u003c")
        tag = (
            f'<script type="application/json" id="replayReport" data-index="{index_hash}" '
            f'data-sha256="{sha(data)}">'.encode() + data + b"</script>\n"
        )
    if judgments:
        from .occurrence_attachment import attach_judgments

        settings = attach_judgments(Path(directory), rows, settings, judgments)
    output.mkdir(parents=True)
    for name in sorted(FILES):
        dest = output / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(READER / "public" / name, dest)
    for row in rows:
        dest = output / row["path"]
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as target:
            raw = (Path(directory) / row["path"]).read_bytes()
            if (report is not None or settings is not None) and hashlib.sha256(raw).hexdigest() != row[
                "sha256"
            ]:
                raise ValueError("Edition changed while building the reader")
            target.write(settings if settings is not None and row["path"] == CONFIG else raw)
    if report is not None and settings is None:
        page = output / "index.html"
        page.write_bytes(page.read_bytes().replace(b"<body ", tag + b"<body ", 1))


def pack(directory, output, *, report=None, guide=None, path_guide=None, judgments=()):
    """Reproducible data-only archive."""
    if Path(directory).resolve() in Path(output).resolve().parents:
        raise ValueError("Keep the archive outside the data folder")
    rows = validate(directory, packets=True)
    from .attachment import attach

    settings = (
        attach(Path(directory), rows, report, guide) if report is not None or guide is not None else None
    )
    if path_guide is not None:
        from .path_guides import attach as attach_path_guide

        settings = attach_path_guide(Path(directory), settings, path_guide)
    if judgments:
        from .occurrence_attachment import attach_judgments

        settings = attach_judgments(Path(directory), rows, settings, judgments)
    with zipfile.ZipFile(output, "x") as archive:
        for row in rows:
            info = zipfile.ZipInfo(row["path"])
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            raw = (Path(directory) / row["path"]).read_bytes()
            if hashlib.sha256(raw).hexdigest() != row["sha256"]:
                raise ValueError("Edition changed while packing")
            archive.writestr(info, settings if settings is not None and row["path"] == CONFIG else raw)
