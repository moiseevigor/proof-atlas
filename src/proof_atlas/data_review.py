"""Compare frequencies by dimension. A new compilation lives in a separate review edition."""

import hashlib
import json
from pathlib import Path
import tempfile

from .frequencies import read_cells
from .manuscript import annotate, flag_dependencies
from .project import validate
from .strata import derive, parse_table, standardize


def table_text(headers, rows):
    lines = [headers, ["---"] * 3]
    for label, (a, b, c, d) in rows:
        lines.append([label, f"{a}/{b}", f"{c}/{d}"])
    return "\n".join("| " + " | ".join(line) + " |" for line in lines)


def changed_table(root, statement, raw):
    spec = statement["frequencies"]
    headers, rows = parse_table(statement["excerpt"])
    old = read_cells(headers, spec, (root / "datasets" / spec["file"]).read_bytes())
    new = read_cells(headers, spec, raw)
    if old.keys() != new.keys():
        raise ValueError(
            "Candidate dimensions changed. Review missing or additional cells before comparing rates"
        )
    changes = []
    moved = 0
    candidate_rows = []
    for label, _ in rows:
        counts = []
        for group in headers[1:]:
            values = []
            for level in spec["levels"]:
                key = label, group, level
                before, j = old[key]
                after, k = new[key]
                moved += int(j != k)
                values.append(after)
                if before != after:
                    changes.append(
                        dict(
                            stratum=label,
                            group=group,
                            outcome=level,
                            original=before,
                            candidate=after,
                            original_record=j,
                            candidate_record=k,
                        )
                    )
            if not sum(values):
                raise ValueError(f"Zero denominator for {label}, {group}")
            counts.extend([values[0], sum(values)])
        candidate_rows.append((label, counts))
    return dict(
        id=statement["id"],
        changed_cells=changes,
        moved_records=moved,
        candidate_table=table_text(headers, candidate_rows),
    )


def compare_rows(old, new):
    differences = []
    for before, after in zip(old["table"]["rows"], new["table"]["rows"], strict=True):
        if before[0] != after[0]:
            raise ValueError("Stratum labels changed")
        if before != after:
            differences.append(
                dict(
                    label=before[0],
                    original=before[1:],
                    candidate=after[1:],
                    order_changed=before[-1] != after[-1],
                )
            )
    return differences


def summary_fields(delta, columns, name, pair, exact_note=""):
    def expression(row):
        return f"{row[0]} {row[2]} {row[1]}"

    rows = [[d["label"], expression(d["original"]), expression(d["candidate"])] for d in delta]
    changed = [d["label"] for d in delta if d["order_changed"]]
    return dict(
        excerpt="\n".join(f"{label} — {before} → {after}" for label, before, after in rows)
        or "No displayed comparison changed.",
        kind="review",
        title="Which comparisons changed?",
        text=(
            "Ordering changed for " + ", ".join(changed) + "."
            if changed
            else "All comparison directions are unchanged."
        ),
        evidence=f"The left value is for {columns[0]} and the right value is for {columns[1]}. Only changed displays are listed. Signs use exact values before rounding."
        + exact_note,
        table=dict(
            caption="Review of " + name,
            columns=["Comparison", "Archived", "Candidate"],
            rows=rows or [["Displayed values", "Same", "Same"]],
        ),
        rests_on=pair,
        limit="The candidate is supplied for review. No manuscript claims have been transferred.",
    )


def rate_note(old, new):
    if old is None:
        return ""
    if old == new:
        return " Both exact standardized rates are unchanged."
    return (
        " Exact standardized fractions in column order changed from "
        + " and ".join(old)
        + " to "
        + " and ".join(new)
        + "."
    )


def check_summary(statement, statements):
    pair = statement["rests_on"]
    before, after = [statements[key] for key in pair]
    if before["table"]["columns"] != after["table"]["columns"] or any(
        "strata" not in s for s in (before, after)
    ):
        raise ValueError("Expected matching comparison columns")
    note = ""
    if before.get("standardize"):
        rates = []
        for item in (before, after):
            rows = parse_table(statements[item["strata"]]["excerpt"])[1]
            rates.append(list(map(str, standardize(rows)[1])))
        note = rate_note(*rates)
    expected = summary_fields(
        compare_rows(before, after), before["table"]["columns"][1:3], statement["data_review"], pair, note
    )
    if any(statement.get(k) != v for k, v in expected.items()):
        raise ValueError("Changed data review summary")


def compare_data(project, candidate, filename=None, *, edition=None, lean="lean"):
    root = Path(project)
    validate(root, packets=True)
    plan_path = root / "annotations.json"
    if not plan_path.is_file():
        raise ValueError("Choose an annotated edition with a frequency CSV")
    plan = json.loads(plan_path.read_bytes())
    statements = plan["statements"]
    tables = [s for s in statements if "frequencies" in s]
    names = {s["frequencies"]["file"] for s in tables}
    if filename is None and len(names) == 1:
        filename = next(iter(names))
    if filename not in names:
        raise ValueError("Choose an archived frequency CSV with --file")
    raw = Path(candidate).read_bytes()
    archived = (root / "datasets" / filename).read_bytes()
    report = dict(
        file=filename,
        original=hashlib.sha256(archived).hexdigest(),
        candidate=hashlib.sha256(raw).hexdigest(),
        tables=[],
        comparisons=[],
        review=[],
        compiled=False,
    )
    updated = {}
    for s in tables:
        if s["frequencies"]["file"] != filename:
            continue
        table = changed_table(root, s, raw)
        report["tables"].append(table)
        updated[s["id"]] = table["candidate_table"]
    changed = {t["id"] for t in report["tables"] if t["changed_cells"]}
    report["status"] = "changed" if changed else "identical" if raw == archived else "same-counts"
    paths = [dict(id=s["id"], status="changed" if s["id"] in changed else "unchanged") for s in statements]
    flag_dependencies(paths, statements)
    for s, item in zip(statements, paths, strict=True):
        if item["review_paths"] or s["id"] in changed:
            report["review"].append(
                dict(id=s["id"], line=s["at"], excerpt=s["excerpt"], paths=item["review_paths"])
            )
    for index, s in enumerate(statements):
        ref = s.get("strata")
        if ref not in updated:
            continue
        original_table = next(t for t in tables if t["id"] == ref)
        adjusted = dict(original_table, excerpt=updated[ref])
        new, _ = derive(s, {ref: adjusted}, index, datasets={filename: raw})
        differences = compare_rows(s, new)
        result = dict(
            id=s["id"],
            table=ref,
            columns=s["table"]["columns"][1:3],
            differences=differences,
            source_changed=s["formal"]["sha256"] != new["formal"]["sha256"],
        )
        if s.get("standardize"):
            for name, text in [
                ("original", next(t["excerpt"] for t in tables if t["id"] == ref)),
                ("candidate", updated[ref]),
            ]:
                weights, values, sign, _ = standardize(parse_table(text)[1])
                result[name + "_standardized"] = dict(
                    weights=weights, values=list(map(str, values)), order=sign
                )
            result["exact_rates_changed"] = (
                result["original_standardized"]["values"] != result["candidate_standardized"]["values"]
            )
            result["weights_changed"] = (
                result["original_standardized"]["weights"] != result["candidate_standardized"]["weights"]
            )
        report["comparisons"].append(result)
    if edition is not None:
        out = Path(edition)
        if root.resolve() in out.resolve().parents or out.exists():
            raise ValueError("Choose a fresh review directory outside the project")
        if not report["comparisons"]:
            raise ValueError("No generated comparisons for this dataset")
        build_review(plan, report, archived, raw, out, lean)
        report["compiled"] = True
    return report


def build_review(plan, report, archived, raw, out, lean):
    """Use only the two reviewed datasets and generated comparisons. Never copy old conclusions."""
    original = {s["id"]: s for s in plan["statements"]}
    statements = []
    sections = []
    groups = []

    def add(excerpt, **fields):
        line = 1 + sum(section.count("\n") + 2 for section in sections)
        sections.append(excerpt)
        statements.append(dict(number=str(len(statements) + 1), at=line, excerpt=excerpt, **fields))

    for i, comp in enumerate(report["comparisons"]):
        source = original[comp["table"]]
        target = original[comp["id"]]
        headers, rows = parse_table(source["excerpt"])
        revised = next(t["candidate_table"] for t in report["tables"] if t["id"] == source["id"])
        groups.append(
            [len(statements), target["id"], "Inspect the archived and candidate arithmetic separately."]
        )
        pair = [f"archivedRate{i}", f"candidateRate{i}"]
        note = rate_note(
            comp.get("original_standardized", {}).get("values"),
            comp.get("candidate_standardized", {}).get("values"),
        )
        summary = summary_fields(comp["differences"], comp["columns"], target["id"], pair, note)
        add(summary.pop("excerpt"), id=f"review{i}", data_review=target["id"], **summary)
        for key, title, text in [
            ("archived", "Archived", table_text(headers, rows)),
            ("candidate", "Candidate", revised),
        ]:
            spec = dict(
                source["frequencies"],
                file=key + ".csv",
                sha256=report["original" if key == "archived" else "candidate"],
            )
            if key == "candidate":
                spec["local_candidate"] = True
            add(
                text,
                id=f"{key}Table{i}",
                kind="observation",
                title=title + " counts",
                text=title
                + " data for "
                + target["id"]
                + ". The frequencies below are checked against the attached file.",
                frequencies=spec,
            )
            add(
                f"{title} comparison for {target['id']}.",
                id=f"{key}Rate{i}",
                strata=f"{key}Table{i}",
                **({"from_records": True} if target.get("from_records") else {}),
                **({"explain_weights": True} if target.get("explain_weights") else {}),
                comparison_label=title,
                standardize=target.get("standardize", False),
            )
    manuscript = "\n\n".join(sections) + "\n"
    review = dict(
        name=plan["name"] + " · Data review",
        key="review-" + report["original"][:12] + "-" + report["candidate"][:12],
        file="review.md",
        sha256=hashlib.sha256(manuscript.encode()).hexdigest(),
        start=0,
        groups=groups,
        lead="Candidate values are unverified inputs. Both sets of arithmetic were compiled for this review.",
        question="Which results depend on the revised counts?",
        statements=statements,
    )
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        (folder / "archived.csv").write_bytes(archived)
        (folder / "candidate.csv").write_bytes(raw)
        (folder / "review.md").write_text(manuscript)
        (folder / "review.json").write_text(json.dumps(review))
        annotate(folder / "review.md", folder / "review.json", out, compile_sources=True, lean=lean)
