"""Private paired assignments and reader-level outcomes from original offline returns."""

from collections import Counter
import json
from pathlib import Path
import secrets
from tempfile import TemporaryDirectory

from . import (
    binding_study,
    study,
    gauges,
    habitats,
    overlap_study,
    menu_study,
    window_study,
    ceiling_study,
    rounding_study,
)
from .study import digest, require


def fresh(project, folder):
    project, folder = Path(project).resolve(), Path(folder).resolve()
    require(
        not folder.exists() and project not in folder.parents, "Choose a fresh folder outside the project"
    )
    folder.parent.mkdir(parents=True, exist_ok=True)
    return folder


def materials(project, plan, modes, folder, *, write=False):
    require(len(modes) == 2 and modes[0] != modes[1], "Select two different conditions")
    if "protocol" in plan:
        from . import assessment

        return assessment.materials(project, plan, modes, folder, write=write)
    return {m: study.prepare(project, plan, m) for m in modes}


def assigned(data, code, modes, pairs, name):
    return dict(data, study=digest(["paired/1", data["study"], code, modes, pairs, name]))


def assign(project, folder, plan, pairs, modes):
    require(type(pairs) is int and pairs > 0, "Supply a positive number of pairs")
    folder = fresh(project, folder)
    with TemporaryDirectory(dir=folder.parent) as tmp:
        stage = Path(tmp) / "pilot"
        for name in ("pages", "responses", "reviews"):
            (stage / name).mkdir(parents=True)
        pages = materials(project, plan, modes, stage, write=True)
        rows = []
        for pair in range(1, pairs + 1):
            order = modes if secrets.randbelow(2) == 0 else modes[::-1]
            for mode in order:
                code = secrets.token_hex(16)
                name = f"{len(rows)+1:04d}.html"
                page = assigned(pages[mode], code, modes, pairs, name)
                (stage / "pages" / name).write_bytes(study.render(page).encode())
                rows.append(dict(pair=pair, page=name, mode=mode, code=code, study=page["study"]))
        register = dict(schema="paired/1", plan=digest(plan), modes=modes, pairs=pairs, assignments=rows)
        (stage / "allocation.json").write_text(json.dumps(register, indent=2))
        stage.rename(folder)


def returns(folder, field):
    require(folder.is_dir(), f"Missing {folder.name} folder")
    values = {}
    for path in sorted(folder.iterdir()):
        if path.name == ".DS_Store":
            continue
        require(path.is_file() and path.suffix.lower() == ".json", f"Unexpected file in {folder.name}")
        obj = json.loads(path.read_bytes())
        require(isinstance(obj, dict) and isinstance(obj.get(field), str), f"Invalid {folder.name} record")
        require(obj[field] not in values, f"Duplicate return in {folder.name}")
        values[obj[field]] = obj
    return values


def credits(report, *, require_records=False):
    rows = report["results"]
    graded = all(r["explanation_credit"] is not None for r in rows)

    def automatic(r):
        return (
            r["correct"]
            and (not (require_records or "steps" in r or "binding" in report) or r["localized"])
            and ("steps" not in r or r["steps"]["correct"] is True)
            and ("quantity" not in r or r["quantity"]["correct"] is True)
        )

    def full(r):
        return automatic(r) and all(r["explanation_credit"].values())

    possible = sum(automatic(r) for r in rows)
    primary = sum(full(r) for r in rows) if graded else None
    return dict(
        primary=primary,
        lower=primary if graded else 0,
        upper=primary if graded else possible,
        correct_verdict=sum(r["correct"] for r in rows),
        unsure=sum(r["verdict"] == "unsure" for r in rows),
        false_acceptance=sum(r["false_acceptance"] is True for r in rows),
        bindings=binding_study.counts(rows) if "binding" in report else None,
        step_results=[(r["correct"], r["steps"]) for r in rows if "steps" in r],
        localized=sum(r["localized"] for r in rows),
        correct_quantity=sum(r["quantity"]["correct"] is True for r in rows if "quantity" in r),
        unsure_quantity=sum(r["quantity"]["correct"] is None for r in rows if "quantity" in r),
        disclosed=any(r["condition_disclosed"] for r in rows) if graded else None,
        full_explanation=sum(all(r["explanation_credit"].values()) for r in rows) if graded else None,
    )


def contrast(pairs):
    """Second condition minus first. Never impute an outcome for a missing reader."""
    differences = []
    low = high = 0
    for a, b in pairs:
        low += b["lower"] - a["upper"]
        high += b["upper"] - a["lower"]
        if a["primary"] is not None and b["primary"] is not None:
            differences.append(b["primary"] - a["primary"])
    return dict(
        complete_pairs=len(differences),
        differences=dict(sorted(Counter(differences).items())),
        complete_pair_mean=sum(differences) / len(differences) if differences else None,
        all_assigned_mean_bounds=[low / len(pairs), high / len(pairs)],
    )


def summarize(project, folder, plan, blind=None):
    folder = Path(folder)
    register = json.loads((folder / "allocation.json").read_bytes())
    require(register["schema"] == "paired/1" and register["plan"] == digest(plan), "Changed study plan")
    modes, n, rows = register["modes"], register["pairs"], register["assignments"]
    require(type(n) is int and n > 0 and len(rows) == 2 * n, "Incomplete allocation")
    pages = materials(project, plan, modes, folder)
    responses = returns(folder / "responses", "study")
    reviews = returns(folder / "reviews", "sheet")
    seen = set()
    pending = {}
    groups = {m: [] for m in modes}
    total = len(plan["tasks"])
    for i, row in enumerate(rows):
        code, mode = row["code"], row["mode"]
        require(
            type(row["pair"]) is int
            and row["pair"] == i // 2 + 1
            and mode in modes
            and (i % 2 == 0 or rows[i - 1]["mode"] != mode),
            "Invalid paired allocation",
        )
        require(isinstance(code, str) and code not in seen, "Duplicate or invalid assignment")
        seen.add(code)
        name = f"{i+1:04d}.html"
        page = assigned(pages[mode], code, modes, n, name)
        require(
            row["page"] == name
            and row["study"] == page["study"]
            and (folder / "pages" / name).read_bytes() == study.render(page).encode(),
            "Assignment or saved page changed",
        )
        response = responses.pop(page["study"], None)
        if response is None:
            groups[mode].append(dict(primary=None, lower=0, upper=total))
            continue
        report = study.score_prepared(page, plan, response)
        report["assigned"] = True
        sheet = study.review_sheet(report)["sheet"]
        review = reviews.pop(sheet, None)
        if review is None:
            pending[sheet] = report
        else:
            study.apply_review(report, review)
        groups[mode].append(
            credits(
                report,
                require_records=plan.get("protocol")
                in (
                    gauges.PROTOCOL,
                    habitats.PROTOCOL,
                    overlap_study.PROTOCOL,
                    menu_study.PROTOCOL,
                    window_study.PROTOCOL,
                    ceiling_study.PROTOCOL,
                    rounding_study.PROTOCOL,
                ),
            )
        )
    require(not responses, "Response outside this allocation")
    require(not reviews, "Review outside this allocation or changed explanation")
    if blind is not None:
        blind = Path(blind).resolve()
        require(
            not any((folder / name).resolve() in blind.parents for name in ("responses", "reviews", "pages")),
            "Keep review sheets outside the collection folders",
        )
        blind = fresh(project, blind)
        with TemporaryDirectory(dir=blind.parent) as tmp:
            stage = Path(tmp) / "sheets"
            stage.mkdir()
            for sheet in sorted(pending):
                (stage / (sheet + ".html")).write_text(study.render_review(pending[sheet]), encoding="utf-8")
            stage.rename(blind)
    counts = {}
    for mode, group in groups.items():
        returned = [r for r in group if "correct_verdict" in r]
        reviewed = [r for r in returned if r["primary"] is not None]
        counts[mode] = dict(
            assigned=n,
            returned=len(returned),
            missing=n - len(returned),
            awaiting_review=len(returned) - len(reviewed),
            reviewed=len(reviewed),
            disclosed_readers=sum(r["disclosed"] for r in reviewed),
            primary_histogram=dict(sorted(Counter(r["primary"] for r in reviewed).items())),
            full_explanations=sum(r["full_explanation"] for r in reviewed),
            **{
                k: sum(r[k] for r in returned)
                for k in (
                    "correct_verdict",
                    "unsure",
                    "false_acceptance",
                    "localized",
                    "correct_quantity",
                    "unsure_quantity",
                )
            },
        )
        if "binding" in plan:
            counts[mode]["bindings"] = {
                k: sum(r["bindings"][k] for r in returned) for k in binding_study.counts([])
            }
        if any("steps" in task for task in plan["tasks"]):
            from .step_study import summarize_steps

            breakdown = summarize_steps(returned, total)
            counts[mode].update(
                step_questions=breakdown,
                correct_steps=sum(r["correct"] for r in breakdown),
                unsure_steps=sum(r["unsure"] for r in breakdown),
            )
    pairs = list(zip(groups[modes[0]], groups[modes[1]], strict=True))
    summary = dict(
        plan=digest(plan),
        allocation=digest(register),
        items_per_reader=total,
        unsupported_per_reader=sum(t["expected"] == "unsupported" for t in plan["tasks"]),
        quantities_per_reader=sum("quantity" in t for t in plan["tasks"]),
        groups=counts,
        comparison=f"{modes[1]} minus {modes[0]}",
        primary=contrast(pairs),
    )
    if "binding" in plan:
        summary["resolution_change"] = contrast(
            [(binding_study.change(a, total), binding_study.change(b, total)) for a, b in pairs]
        )
    return summary
