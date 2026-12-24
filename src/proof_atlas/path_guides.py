"""Edition-specific comparisons of a manuscript excerpt with one applied theorem."""

import json
from pathlib import Path

from .contract import CONFIG, MAX_INDEX
from .replay import canonical, sha


def checked(value, report, books, root=None):
    if "guide" not in value:
        return
    try:
        raw = value["guide"].encode()
        guide = json.loads(raw)
        if sha(raw) != value["guide_sha256"] or guide["report"] != value["sha256"]:
            raise ValueError("Path guide digest or scan mismatch")
        if not isinstance(guide["entries"], list) or not guide["entries"]:
            raise ValueError("Missing path explanations")
        seen = set()
        for entry in guide["entries"]:
            fields = ["question", "excerpt", "binder"]
            if "answer" in entry or "limit" in entry:
                fields.extend(["answer", "limit"])
            for key in fields:
                if not isinstance(entry[key], str) or not entry[key].strip():
                    raise ValueError("Empty path guide field")
            index = entry["witness"]
            step = entry["step"]
            line = entry["line"]
            if any(type(n) is not int or n < 0 for n in (index, step, line)) or line == 0 or index in seen:
                raise ValueError("Invalid path guide location")
            seen.add(index)
            row = report["witnesses"][index]
            use = (row["left"] + row["right"])[step]
            (call,) = [
                c
                for c in report["joint"]["calls"]
                if all(c[k] == use[k] for k in ("origin", "target", "route"))
            ]
            (premise,) = [
                a
                for a in call["arguments"]
                if a["proposition"] and not a["instance"] and a["binder"] == entry["binder"]
            ]
            if premise["expected"] != entry["expected"] or call["result"] != entry["result"]:
                raise ValueError("Path guide premise or result mismatch")
            if root is not None:
                book = books[row["book"]]
                data = (root / book["file"]).read_bytes()
                lines = data.decode().replace("\r\n", "\n").split("\n")
                end = line + entry["excerpt"].count("\n")
                if sha(data) != book["sha"] or "\n".join(lines[line - 1 : end]) != entry["excerpt"]:
                    raise ValueError("Path guide excerpt mismatch")
    except (AttributeError, TypeError, KeyError, IndexError, RecursionError, OverflowError) as err:
        raise ValueError("Malformed path guide") from err


def attach(root, settings, path):
    config = json.loads(settings if settings is not None else (root / CONFIG).read_bytes())
    value = config.get("chainEvidence")
    if not value:
        raise ValueError("A path guide requires a portable joint scan")
    raw = Path(path).read_bytes()
    value.update(guide=raw.decode(), guide_sha256=sha(raw))
    result = canonical(config)
    if len(result) > MAX_INDEX:
        raise ValueError("Path guide exceeds the configuration size limit")
    checked(value, json.loads(value["report"]), json.loads((root / "books.json").read_bytes()), root)
    return result
