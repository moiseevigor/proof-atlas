"""Anchor editorial readings to exact text in a specific manuscript edition."""

from collections import deque
import gzip
import hashlib
import json
from pathlib import Path
import re

from .lean import axiom_commands, compile_generated, module_index, module_links
from .local_modules import compile_project, support_sources, dependencies, visible
from .frequency_certificate import input_routes, source_table
from .inputs import mapped_inputs
from .frequencies import frequencies
from .tracing import source_routes


def book_source(filename):
    """Return the contract filename and header preceding the original bytes."""
    if Path(filename).name != filename or filename.startswith(".") or "\\" in filename or "\0" in filename:
        raise ValueError("Use a simple manuscript filename")
    if filename.endswith(".tex"):
        return filename, b""
    if filename.endswith((".md", ".txt")):
        return "transcript.tex", b"\\endinput\n"
    raise ValueError("Use a .tex, .md or .txt manuscript")


class Manuscript:
    def __init__(self, data):
        if data.startswith(b"\xef\xbb\xbf") or b"\0" in data:
            raise ValueError("Expected UTF-8 manuscript without BOM or NUL")
        self.raw = data
        self.sha = hashlib.sha256(data).hexdigest()
        self.text = data.decode("utf-8").replace("\r\n", "\n")
        if "\r" in self.text:
            raise ValueError("Use LF or CRLF line endings")
        self.starts = [0] + [m.end() for m in re.finditer("\n", self.text)]

    def locate(self, quote, line=None):
        """One exact start on the specified line, or one in the whole file."""
        if not isinstance(quote, str) or not quote.strip():
            raise ValueError("Empty manuscript excerpt")
        if line is None:
            start, stop = 0, len(self.text)
        else:
            if type(line) is not int or not 1 <= line <= len(self.starts):
                raise ValueError("Invalid manuscript line")
            start = self.starts[line - 1]
            stop = self.starts[line] if line < len(self.starts) else len(self.text)
        end = min(len(self.text), stop + len(quote) - 1)
        pos = self.text.find(quote, start, end)
        if pos < 0:
            raise ValueError(f"Missing manuscript excerpt at line {line}")
        if self.text.find(quote, pos + 1, end) >= 0:
            raise ValueError("Ambiguous manuscript excerpt. Supply a start line or more context")
        if line is None:
            line = self.text.count("\n", 0, pos) + 1
        return line, line + quote.count("\n")


def check_quotes(books, terms, root):
    sources = {book["file"]: Manuscript((root / book["file"]).read_bytes()) for book in books}
    for i, term in enumerate(terms):
        try:
            if term.get("at") is None:
                raise ValueError("Missing manuscript line")
            sources[term["source"]].locate(term["quote"], term["at"])
        except (ValueError, KeyError) as error:
            raise ValueError(f"atlas.json[{i}] {term['name']}: {error}") from error
    return sources


def anchor(paper, source):
    if paper["sha256"] != source.sha:
        raise ValueError("Manuscript edition changed. Review the source and its annotations")
    statements = []
    for item in paper["statements"]:
        line, end = source.locate(item["excerpt"], item.get("at"))
        statements.append(dict(item, at=line, end=end))
    if any("paired_counts" in s for s in statements):
        from .paired import check_lines

        check_lines(statements, source)
    return dict(paper, statements=statements)


def generator(statement, datasets):
    if "order_claim" in statement and "strata" not in statement:
        raise ValueError("Use order_claim with strata")
    if (
        len(
            {
                "measurement",
                "change_case",
                "strata",
                "sensitivity",
                "reversal",
                "separation",
                "units",
                "frequency_audit",
                "subsets",
                "paired_counts",
                "missed_detections",
            }.intersection(statement)
        )
        > 1
    ):
        raise ValueError("Use one derivation per statement")
    if "certify_coverage" in statement and (
        statement["certify_coverage"] is not True or statement.get("certify_subsets") is not True
    ):
        raise ValueError("Use certify_coverage true with certify_subsets true")
    if "certify_subsets" in statement and "subsets" not in statement:
        raise ValueError("Use certify_subsets with subsets")
    if "certify_allocations" in statement and (
        statement["certify_allocations"] is not True or "missed_detections" not in statement
    ):
        raise ValueError("Use certify_allocations true with missed_detections")
    if "replacement_sensitivity" in statement and (
        statement["replacement_sensitivity"] is not True or "paired_counts" not in statement
    ):
        raise ValueError("Use replacement_sensitivity true with paired_counts")
    if "paired_counts" in statement:
        from .paired import derive

        return "paired_counts", derive
    if "missed_detections" in statement:
        from .detections import derive

        return "missed_detections", derive
    if "subsets" in statement:
        from functools import partial
        from .subsets import derive

        if type(statement.get("certify_subsets", False)) is not bool:
            raise ValueError("Expected a boolean for certify_subsets")
        if statement.get("certify_subsets"):
            return "subsets", partial(derive, datasets=datasets)
        if "formal" in statement:
            raise ValueError("Use certify_subsets for linked selection checks")
    if "explain_weights" in statement and "strata" not in statement:
        raise ValueError("Use explain_weights on a strata comparison")
    if "from_records" in statement and "strata" not in statement:
        raise ValueError("Use from_records on a strata comparison")
    if "frequency_audit" in statement:
        from functools import partial
        from .frequency_certificate import derive

        if statement["frequency_audit"] is not True or "frequencies" not in statement:
            raise ValueError("Use frequency_audit true on an indexed frequency table")
        return "frequency_audit", partial(derive, raw=datasets[statement["frequencies"]["file"]])
    if "units" in statement:
        from .units import derive

        return "units", derive
    if "separation" in statement:
        from .separation import derive

        return "separation", derive
    if "reversal" in statement:
        from functools import partial
        from .reversals import derive

        return "reversal", partial(derive, datasets=datasets)
    if "sensitivity" in statement:
        from .sensitivity import derive

        return "sensitivity", derive
    if "change_case" in statement:
        from .change_case import derive

        return "change_case", derive
    if "measurement" in statement:
        from .measurement import derive

        return "measurement", derive
    if "strata" in statement:
        from functools import partial
        from .strata import derive

        return "strata", partial(derive, datasets=datasets)
    return None, None


def annotate(file, plan, out, *, compile_sources=False, lean="lean"):
    from .starter import build

    file, plan = Path(file), Path(plan)
    source = Manuscript(file.read_bytes())
    paper = anchor(json.loads(plan.read_bytes()), source)
    if paper["file"] != file.name or "bounds" in paper:
        raise ValueError("Expected the named manuscript and its annotation plan")
    book_source(file.name)
    datasets = frequencies(paper, plan.parent)
    formal = {}
    modules = {}
    sources = {}
    support = support_sources(paper, plan.parent)
    statements = {s["id"]: s for s in paper["statements"]}
    for index, s in enumerate(paper["statements"]):
        kind, derive = generator(s, datasets)
        if derive:
            if not compile_sources:
                raise ValueError(f"A {kind} plan requires --compile")
            fields, generated = derive(s, statements, index)
            if set(fields).intersection(s):
                raise ValueError(f"Leave generated {kind} fields out of the input plan")
            s.update(fields)
            formal[s["id"]] = compile_generated(s, generated, lean)
            continue
        if "formal" not in s:
            continue
        if not compile_sources:
            raise ValueError("This plan requires --compile for trusted Lean sources")
        spec = s["formal"]
        module = spec["module"]
        if not module.isidentifier():
            raise ValueError("Use a simple Lean module name")
        src = plan.parent / (module + ".lean")
        raw = src.read_bytes()
        if b"\r" in raw:
            raise ValueError("Use LF line endings for the Lean source")
        if hashlib.sha256(raw).hexdigest() != spec["sha256"]:
            raise ValueError("Lean source changed")
        sources[module] = raw.decode()
        group = modules.setdefault(module, {})
        if spec["name"] in group:
            raise ValueError("Duplicate theorem in annotation plan")
        group[spec["name"]] = s
    requests = {
        module: {
            name: (s["formal"]["dependency"], [a["lean"] for a in s.get("alignment", [])])
            for name, s in group.items()
        }
        for module, group in modules.items()
    }
    for module, records in compile_project(sources, requests, support, lean).items():
        for name, record in records.items():
            formal[modules[module][name]["id"]] = record
    build(paper, out, formal=formal, manuscript=source, datasets=datasets, support=support)


def check_annotations(root, sources, books, terms):
    from .starter import render

    plan = json.loads((root / "annotations.json").read_bytes())
    filename, header = book_source(plan["file"])
    offset = header.count(b"\n")
    if len(books) != 1 or books[0]["file"] != filename:
        raise ValueError("Wrong annotated manuscript")
    source = sources[filename]
    if header:
        original = Manuscript((root / "original" / plan["file"]).read_bytes())
        if source.raw != header + original.raw:
            raise ValueError("Transcript differs from the original manuscript")
        source = original
    paper = anchor(plan, source)
    datasets = frequencies(paper, root / "datasets", checking=True)
    place = {s["id"]: i for i, s in enumerate(paper["statements"])}
    support = support_sources(paper, root / "lean")
    if any(not t["module"].isidentifier() for t in terms):
        raise ValueError("Invalid annotated Lean module")
    scopes = dependencies(
        {t["module"]: (root / "lean" / (t["module"] + ".lean")).read_text() for t in terms}, support
    )
    used = [[] for _ in paper["statements"]]
    for i, statement in enumerate(paper["statements"]):
        for ref in dict.fromkeys(statement.get("rests_on", [])):
            used[place[ref]].append(i)
    linked = 0
    for i, (s, c) in enumerate(zip(paper["statements"], books[0]["claims"], strict=True)):
        if "data_review" in s:
            from .data_review import check_summary

            check_summary(s, {item["id"]: item for item in paper["statements"]})
        line = s["at"] + offset
        ids = []
        traces = None
        mapping = {}
        kind, derive = generator(s, datasets)
        if derive:
            fields, _ = derive(s, {item["id"]: item for item in paper["statements"]}, i)
            if any(s.get(k) != v for k, v in fields.items()):
                raise ValueError(f"Changed {kind} derivation for " + s["id"])
        if "formal" in s:
            spec = s["formal"]
            if not spec["module"].isidentifier():
                raise ValueError("Invalid annotated Lean module")
            t = terms[linked]
            expected = dict(
                module=spec["module"],
                name=spec["name"],
                dep=spec["dependency"],
                scope=s["scope"],
                title=s["title"],
                claim=s["id"],
                at=line,
                source=filename,
                quote=s["excerpt"],
            )
            if any(t[k] != v for k, v in expected.items()):
                raise ValueError("Changed formal link for " + s["id"])
            packet = json.loads(gzip.decompress((root / f"terms/{linked}.gz").read_bytes()))
            src = (root / "lean" / (t["module"] + ".lean")).read_bytes().decode("utf-8")
            siblings = module_index(terms, t["module"])
            suffix = axiom_commands(siblings)
            if len(siblings) > 1:
                if any(terms[j]["hash"] != t["hash"] for j in siblings.values()):
                    raise ValueError("Different object hashes for one module")
            if t["links"] != module_links(packet, visible(terms, scopes[t["module"]])):
                raise ValueError("Changed shared module links")
            original = src.removesuffix(suffix)
            if (
                not src.endswith(suffix)
                or hashlib.sha256(original.encode()).hexdigest() != spec["sha256"]
                or packet["lean"] != original.strip()
            ):
                raise ValueError("Changed Lean source for " + s["id"])
            if s.get("alignment"):
                traces = source_routes(packet)
            mapping = mapped_inputs(s, packet, traces or {})
            ids = [linked]
            linked += 1
        elif any("premises" in item for item in s.get("alignment", [])):
            raise ValueError("Unlinked input premise")
        source_rows = None
        table = source_table(s, paper["statements"], place)
        if table is not None:
            source_rows = input_routes(table, packet, datasets[table["frequencies"]["file"]])
        expected = render(s, ids, paper, place, traces, mapping, source_rows, datasets)
        if (
            c["id"] != s["id"]
            or c["ids"] != ids
            or c["cites"] != {str(place[ref]): line for ref in s.get("rests_on", [])}
            or c["used"] != used[i]
            or c["kind"] != s["kind"]
            or c["number"] != s["number"]
            or c["line"] != line
            or c["end"] != s["end"] + offset
            or c["title"] != s["title"]
            or c["scope"] != s.get("scope", "")
            or (root / f"read/0-{i}.html").read_text() != expected
        ):
            raise ValueError("Changed manuscript annotation for " + s["id"])
    if linked != len(terms):
        raise ValueError("Unexpected formal evidence")


def compare(project, candidate, filename=None):
    """Report exact relocation candidates, never transfer evidence."""
    from .project import validate

    root = Path(project)
    validate(root, packets=True)
    books = json.loads((root / "books.json").read_bytes())
    candidate = Path(candidate)
    plan_path = root / "annotations.json"
    plan = json.loads(plan_path.read_bytes()) if plan_path.is_file() else None
    if plan and filename == plan["file"]:
        filename = books[0]["file"]
    filename = filename or (books[0]["file"] if len(books) == 1 else candidate.name)
    matches = [b for b in books if b["file"] == filename]
    if len(matches) != 1:
        raise ValueError("Choose an existing manuscript with --file")
    current = Manuscript(candidate.read_bytes())
    if plan:
        items = [(s["id"], s["at"], s["excerpt"]) for s in plan["statements"]]
    else:
        items = [
            (t["name"], t["at"], t["quote"])
            for t in json.loads((root / "atlas.json").read_bytes())
            if t["source"] == filename
        ]
    changes = []
    for name, line, quote in items:
        first = current.text.find(quote)
        target = None
        if first < 0:
            status = "missing"
        elif current.text.find(quote, first + 1) >= 0:
            status = "ambiguous"
        else:
            target = current.text.count("\n", 0, first) + 1
            status = "same-line" if line == target else "moved"
        changes.append(dict(id=name, original=line, candidate=target, status=status))
    if plan:
        flag_dependencies(changes, plan["statements"])
        attach_input_reviews(root, plan, changes, books[0])
    return dict(
        file=plan["file"] if plan else filename,
        original=plan["sha256"] if plan else matches[0]["sha"],
        candidate=current.sha,
        excerpts=changes,
        coverage="annotated statements" if plan else "indexed theorem excerpts",
    )


def flag_dependencies(changes, statements):
    """Report one shortest editorial path to each altered or ambiguous premise."""
    by_id = {s["id"]: s for s in statements}
    uncertain = {c["id"] for c in changes if c["status"] in ("missing", "ambiguous", "changed")}
    for change in changes:
        paths = []
        queue = deque([[change["id"]]])
        seen = {change["id"]}
        while queue:
            path = queue.popleft()
            for dep in by_id[path[-1]].get("rests_on", []):
                if dep in seen:
                    continue
                seen.add(dep)
                extended = path + [dep]
                if dep in uncertain:
                    paths.append(extended)
                queue.append(extended)
        change["review_paths"] = paths


def attach_input_reviews(root, plan, changes, book):
    """Preserve every mapped direct premise, even with multiple paths to one change."""
    by_id = {c["id"]: c for c in changes}
    for s, claim in zip(plan["statements"], book["claims"], strict=True):
        if not any("premises" in item for item in s.get("alignment", [])):
            continue
        index = claim["ids"][0]
        packet = json.loads(gzip.decompress((root / f"terms/{index}.gz").read_bytes()))
        mapping = mapped_inputs(s, packet, source_routes(packet))
        review = []
        for span, row in mapping.items():
            paths = []
            for premise in row["premises"]:
                change = by_id[premise]
                if change["status"] in ("missing", "ambiguous"):
                    paths.append([s["id"], premise])
                paths.extend([s["id"], *path] for path in change["review_paths"] if s["id"] not in path)
            if paths:
                review.append(dict(index=index, theorem=packet["name"], span=span, paths=paths, **row))
        by_id[s["id"]]["input_reviews"] = review
