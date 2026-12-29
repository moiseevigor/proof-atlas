import argparse
from contextlib import ExitStack
import sys
import json
import tempfile
from zipfile import BadZipFile
import subprocess
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from . import READER, study, project_source
from .project import build, pack, validate
from .starter import init


class ReaderServer(ThreadingHTTPServer):
    request_queue_size = 128


def main():
    parser = argparse.ArgumentParser(description="Read trusted ProofAtlas/2 projects.")
    commands = parser.add_subparsers(dest="command", required=True)
    link = commands.add_parser("link", help="print a pinned claim or Lean occurrence fragment")
    link.add_argument("project", type=Path)
    link.add_argument("book", type=int)
    link.add_argument("claim", type=int)
    link.add_argument("--id", type=int)
    link.add_argument("--route")
    revision = commands.add_parser("compare-link", help="inspect a pinned citation across two editions")
    revision.add_argument("original", type=Path)
    revision.add_argument("candidate", type=Path)
    revision.add_argument("fragment", help="quoted fragment or full citation URL")
    revision.add_argument("--site", type=Path, help="write a local comparison and both readers")
    revision.add_argument("--compile", action="store_true", help="execute both trusted Lean source editions and compare local statement definitions")
    revision.add_argument("--case", action="append", default=[], help="specialize both equivalences on comma-separated numeric inputs with --compile (repeatable)")
    revision.add_argument("--lean", default="lean")
    cases = commands.add_parser("case-study", help="write a two-pass prediction exercise from a trusted comparison")
    cases.add_argument("comparison", type=Path)
    cases.add_argument("output", type=Path)
    predictions = commands.add_parser("score-cases", help="check predictions against a trusted comparison")
    predictions.add_argument("comparison", type=Path)
    predictions.add_argument("response", type=Path)
    grading = predictions.add_mutually_exclusive_group()
    grading.add_argument("--blind", type=Path, help="write a separate explanation review sheet")
    grading.add_argument("--review", type=Path, help="include human explanation judgments")
    host = commands.add_parser("prepare-host", help="validate once and print the prepared edition pin")
    host.add_argument("project", type=Path)
    host.add_argument("output", type=Path)
    storage = commands.add_parser("check-host", help="check the pinned manifest and all prepared files")
    storage.add_argument("directory", type=Path)
    storage.add_argument("--pin", required=True)
    export = commands.add_parser(
        "export-reader", help="write the installed reader as a Bistro template directory"
    )
    export.add_argument("output", type=Path)
    reading = commands.add_parser(
        "review-orders", help="write an offline interpretation form without proposed formulas or results"
    )
    reading.add_argument("project", type=Path)
    reading.add_argument("output", type=Path)
    readings = commands.add_parser(
        "compare-orders", help="compare returned interpretations with archived count comparisons"
    )
    readings.add_argument("project", type=Path)
    readings.add_argument("reviews", type=Path, nargs="+")
    readings.add_argument("--site", type=Path, help="write a private site with explanations and proof links")
    readings.add_argument(
        "--compile", action="store_true", help="compile distinct disputed comparisons in the private site"
    )
    readings.add_argument("--lean", default="lean")
    bridge = commands.add_parser("bridge", help="compile a trusted proof comparing guided Lean hypotheses")
    bridge.add_argument("project", type=Path)
    bridge.add_argument("plan", type=Path, nargs="?")
    bridge.add_argument("proof", type=Path, nargs="?")
    bridge.add_argument("--objects", type=Path)
    bridge.add_argument("--lean", default="lean")
    bridge.add_argument("--compile", required=True, action="store_true", help="execute trusted Lean code")
    alternate = commands.add_parser("alternate", help="check a trusted alternative proof with fewer axioms")
    alternate.add_argument("project", type=Path)
    alternate.add_argument("plan", type=Path, nargs="?")
    alternate.add_argument("proof", type=Path, nargs="?")
    alternate.add_argument("--objects", type=Path)
    alternate.add_argument("--lean", default="lean")
    alternate.add_argument("--compile", required=True, action="store_true", help="execute trusted Lean code")
    counter = commands.add_parser("counterexamples", help="check failures of individual hypotheses")
    counter.add_argument("project", type=Path)
    counter.add_argument("cases", type=Path, nargs="?")
    counter.add_argument("--objects", type=Path)
    counter.add_argument("--lean", default="lean")
    counter.add_argument("--compile", required=True, action="store_true", help="execute trusted Lean code")
    resolve = commands.add_parser("resolve-grid", help="check conclusions with missing inputs")
    resolve.add_argument("project", type=Path)
    resolve.add_argument("request", type=Path)
    resolve.add_argument("--objects", type=Path)
    resolve.add_argument("--lean", default="lean")
    resolve.add_argument("--rule-proof", type=Path, help="trusted Lean proof term for an open universal claim")
    resolve.add_argument("--save-guide", type=Path, help="write a new guide containing the checked answer")
    resolve.add_argument("--title", help="short title for this answer")
    resolve.add_argument("--explanation", help="explain the scope of this answer")
    resolve.add_argument("--replay-answer", action="store_true", help="execute and compare the archived answer with --compile")
    resolve.add_argument("--source", type=Path, help="write the checked Lean file to a new path")
    resolve.add_argument("--compile", action="store_true", help="execute trusted Lean code")
    run_check = commands.add_parser("check-run", help="check recorded readings against both models")
    run_check.add_argument("project", type=Path)
    run_check.add_argument("request", type=Path, nargs="?", help="JSON selection or CSV log, omit for the attached run")
    run_check.add_argument("--save-guide", type=Path, help="write a portable guide with the compiled CSV run")
    run_check.add_argument("--objects", type=Path)
    run_check.add_argument("--lean", default="lean")
    run_check.add_argument("--source", type=Path, help="write the checked Lean file to a new path")
    run_check.add_argument("--compile", action="store_true", help="execute trusted Lean code")
    design = commands.add_parser("check-design", help="verify a shared-offset measurement selection")
    design.add_argument("project", type=Path)
    design.add_argument("request", type=Path)
    design.add_argument("--objects", type=Path)
    design.add_argument("--lean", default="lean")
    design.add_argument("--source", type=Path, help="write the checked Lean file to a new path")
    design.add_argument("--compile", action="store_true", help="execute trusted Lean code")
    measurement = commands.add_parser("compare-models", help="compare two integer prediction functions under bounded error")
    measurement.add_argument("project", type=Path)
    measurement.add_argument("plan", type=Path, nargs="?")
    measurement.add_argument("--objects", type=Path)
    measurement.add_argument("--lean", default="lean")
    measurement.add_argument("--compile", required=True, action="store_true", help="execute trusted Lean code")
    grid = commands.add_parser("grid", help="check a finite grid of inputs against a theorem")
    grid.add_argument("project", type=Path)
    grid.add_argument("plan", type=Path, nargs="?")
    grid.add_argument("--objects", type=Path)
    grid.add_argument("--lean", default="lean")
    grid.add_argument("--compile", required=True, action="store_true", help="execute trusted Lean code")
    reviews = commands.add_parser("check-reviews", help="check the targets of exported local judgments")
    reviews.add_argument("project", type=Path)
    reviews.add_argument("reviews", type=Path, nargs="+")
    reviews.add_argument("--report", type=Path, help="classified replay for hypothesis reviews if not attached")
    premises = commands.add_parser("check-premises", help="verify exported hypothesis review selections")
    premises.add_argument("project", type=Path)
    premises.add_argument("reviews", type=Path, nargs="+")
    premises.add_argument("--report", type=Path, help="classified replay if not attached")
    mapping = commands.add_parser("premise-map", help="inventory reported hypotheses and review coverage")
    mapping.add_argument("project", type=Path)
    mapping.add_argument("reviews", type=Path, nargs="*")
    mapping.add_argument("--guide", type=Path, help="edition-specific reading notes")
    mapping.add_argument("--report", type=Path, help="classified replay if not attached")
    mapping.add_argument(
        "--site", type=Path, help="create a private review site including supplied judgments"
    )
    shared = commands.add_parser("shared-inputs", help="find local proofs supplied to multiple declarations")
    shared.add_argument("project", type=Path)
    shared.add_argument("--report", type=Path, help="classified replay if not attached")
    citations = commands.add_parser(
        "citations", help="compare article citations with archived Lean references"
    )
    citations.add_argument("project", type=Path)
    citations.add_argument(
        "--chains", action="store_true", help="check for a common Lean declaration across two citations"
    )
    citations.add_argument(
        "--arguments", action="store_true", help="trace inputs at each distinct proof reference"
    )
    citations.add_argument("--objects", action="append", type=Path, default=[], help="scan trusted compiled modules for intermediate theorem references, repeat for more paths")
    citations.add_argument("--lean", default="lean")
    citations.add_argument("--check-joins", action="store_true", help="import and kernel-check the newly joined paths together")
    citations.add_argument("--import-path", type=Path, action="append", default=[], help="trusted supporting Lean library for --check-joins, repeat as needed")
    citations.add_argument("--site", type=Path, help="build a reader with checked helper paths")
    replay_cmd = commands.add_parser("replay", help="verify archived proof expressions with Lean 4.33.1")
    replay_cmd.add_argument("project", type=Path)
    evidence = replay_cmd.add_mutually_exclusive_group(required=True)
    evidence.add_argument(
        "--compile", action="store_true", help="execute trusted self-contained archived Lean source"
    )
    evidence.add_argument(
        "--objects",
        action="append",
        type=Path,
        help="trusted module directory or ZIP, repeat for additional locations",
    )
    replay_cmd.add_argument(
        "--explain-helpers",
        action="store_true",
        help="import trusted modules to show helper statements and source locations, including --scan-helpers and --classify-inputs",
    )
    replay_cmd.add_argument(
        "--scan-helpers",
        action="store_true",
        help="match unindexed theorem and axiom names in replayed objects",
    )
    replay_cmd.add_argument(
        "--classify-inputs",
        action="store_true",
        help="use Lean to identify proposition-valued inputs during replay",
    )
    replay_cmd.add_argument(
        "--import-path",
        action="append",
        type=Path,
        default=[],
        help="trusted Lean dependency directory for object classification, repeat as needed",
    )
    replay_cmd.add_argument(
        "--isolate-module",
        action="append",
        default=[],
        help="place the named indexed module in a second classification environment, repeat for its dependents",
    )
    replay_cmd.add_argument(
        "--check-calls",
        action="store_true",
        help="compare required and supplied types at cited calls, including input classification",
    )
    replay_cmd.add_argument(
        "--check-omissions",
        action="store_true",
        help="ask the Lean kernel to check deletion of each eligible unreferenced hypothesis",
    )
    replay_cmd.add_argument(
        "--check-results",
        action="store_true",
        help="compare remaining quantified types and apply unpaired inputs symbolically in Lean",
    )
    replay_cmd.add_argument(
        "--check-axioms", action="store_true", help="trace axiom dependencies to statement and proof references in Lean"
    )
    replay_cmd.add_argument("--lean", default="lean")
    draft = commands.add_parser("draft", help="create a private offline manuscript selection editor")
    draft.add_argument("manuscript", type=Path)
    draft.add_argument("output", type=Path)
    draft.add_argument(
        "--lean-source",
        type=Path,
        action="append",
        help="include a local Lean module as text, repeat for imports",
    )
    draft.add_argument("--resume", type=Path, help="resume a saved editor plan")
    redraft = commands.add_parser(
        "redraft", help="recover an offline editor and sources from an annotated edition"
    )
    redraft.add_argument("project", type=Path)
    redraft.add_argument("output", type=Path)
    annotate = commands.add_parser(
        "annotate", help="link readings to a TeX, Markdown or plain-text manuscript"
    )
    annotate.add_argument("manuscript", type=Path)
    annotate.add_argument("plan", type=Path)
    annotate.add_argument("output", type=Path)
    annotate.add_argument(
        "--compile", action="store_true", help="execute trusted Lean files named by the plan"
    )
    annotate.add_argument("--lean", default="lean")
    compare = commands.add_parser(
        "compare", help="locate excerpts in a candidate manuscript without transferring links"
    )
    compare.add_argument("project", type=Path)
    compare.add_argument("candidate", type=Path)
    compare.add_argument("--file", help="original filename in multi-book editions")
    comparison = commands.add_parser(
        "check-comparison", help="validate a compiled register comparison site without running Lean"
    )
    comparison.add_argument("site", type=Path)
    units = commands.add_parser("compare-units", help="compare two annotated registers by report ID")
    units.add_argument("original", type=Path)
    units.add_argument("candidate", type=Path)
    units.add_argument("--claim", help="units conclusion ID in both editions")
    units.add_argument("--compile", action="store_true", help="compile a new Lean comparison in the site")
    units.add_argument(
        "--transcribe",
        action="store_true",
        help="compile the comparison and independently parse numeric manuscript rows in Lean",
    )
    units.add_argument("--lean", default="lean")
    units.add_argument("--site", type=Path, help="build a static comparison and both readers")
    data = commands.add_parser("compare-data", help="trace revised frequencies through the annotated claims")
    data.add_argument("project", type=Path)
    data.add_argument("candidate", type=Path)
    data.add_argument("--file", help="archived CSV filename when several are available")
    data.add_argument(
        "--edition", type=Path, help="compile both sets of comparisons in a fresh review edition"
    )
    data.add_argument("--lean", default="lean")
    bounds = commands.add_parser("bounds", help="compile linear interval claims using Lean 4.33.1")
    bounds.add_argument("spec", type=Path)
    bounds.add_argument("output", type=Path)
    bounds.add_argument("--lean", default="lean", help="Lean 4.33.1 executable")
    inputs = commands.add_parser("inputs", help="trace statement inputs into a compiled proof")
    inputs.add_argument("project", type=Path)
    inputs.add_argument("index", type=int)
    inspect = commands.add_parser("inspect", help="show the enclosing Lean expressions at a packet route")
    inspect.add_argument("project", type=Path)
    inspect.add_argument("index", type=int)
    inspect.add_argument("route")
    inspect.add_argument("--bindings", action="store_true", help="Compare binders of a selected variable")
    check_type = inspect.add_mutually_exclusive_group()
    check_type.add_argument("--compile", action="store_true", help="Compile trusted source dependencies and check the expression with Lean")
    check_type.add_argument("--objects", action="append", type=Path, default=[], help="Check with a trusted compiled library (repeatable)")
    inspect.add_argument("--import-path", action="append", type=Path, default=[])
    inspect.add_argument("--also", action="append", default=[], help="Check another absolute route in the same declaration")
    inspect.add_argument("--html", type=Path, help="Write an offline kernel report with expression navigation")
    inspect.add_argument("--lean", default="lean")
    commands.add_parser("reader-path", help="print the shared template directory")
    coverage = commands.add_parser("coverage", help="Compare statement-level correspondence across editions")
    coverage.add_argument("project", type=Path)
    coverage.add_argument("--book", type=int, default=0)
    coverage.add_argument("--previous", type=Path, help="Older edition or archived coverage JSON")
    coverage.add_argument("--json", action="store_true", help="Export the complete coverage snapshot")
    copies = commands.add_parser("review-pdf", help="typeset each article beside its ideas and its Lean statements")
    copies.add_argument("project", type=Path)
    copies.add_argument("output", type=Path, help="new folder for the PDFs")
    copies.add_argument("--book", type=int, action="append", help="one article, counted from 0 (repeatable)")
    copies.add_argument("--folder", type=Path, help="folder the article's .tex is in, for its figures and references")
    copies.add_argument("--link", default="", help="reader address that ends in at=, to link each Lean result")
    copies.add_argument("--lean", type=Path, help="the project's own Lean folder, for definitions the edition does not carry")
    copies.add_argument("--tex", action="store_true", help="write the LaTeX instead of the PDF")
    copies.add_argument("--add", action="store_true", help="also put the PDFs into the edition, where the reader offers them")
    drawings = commands.add_parser("figures", help="Add interactive figures to an edition, bound to their statements and Lean results")
    drawings.add_argument("project", type=Path, help="edition folder")
    drawings.add_argument("plan", type=Path, help="JSON list of figures (docs/figures.md)")
    for cmd in ("init", "check", "serve", "build", "pack"):
        p = commands.add_parser(cmd)
        if cmd in ("check", "serve"):
            p.add_argument(
                "project",
                type=Path,
                nargs="?",
                default=Path("."),
                help="edition folder, repository or trusted ZIP (default: current folder)",
            )
        else:
            p.add_argument("project", type=Path)
        if cmd in ("build", "pack"):
            p.add_argument("output", type=Path)
        if cmd == "pack":
            p.add_argument("--path-guide", type=Path, help="Compare manuscript excerpts with recovered Lean calls")
        if cmd in ("serve", "build", "pack"):
            p.add_argument(
                "--guide", type=Path, help="Carry an editorial reading guide with a classified report"
            )
            p.add_argument("--judgments", type=Path, action="append", help="Include saved inspect JSON with kernel positions (repeatable)")
            p.add_argument("--report", type=Path, help="Attach an unsigned replay JSON for this edition")
        if cmd == "serve":
            p.add_argument("--port", type=int, default=8766)
        if cmd == "init":
            source = p.add_mutually_exclusive_group()
            source.add_argument("--paper", type=Path)
            source.add_argument(
                "--example",
                choices=[
                    "mendel",
                    "expansion",
                    "precision",
                    "digits",
                    "nearest",
                    "drift",
                    "transfer",
                    "calibration",
                    "weighing",
                    "weighing-guided",
                    "weighing-applied",
                    "weighing-modules",
                    "survey",
                    "order",
                    "identity",
                    "samples",
                    "models",
                    "logged",
                    "touching",
                    "tags",
                    "probe-errors",
                    "overlap",
                    "ponds",
                    "plots",
                    "returned",
                    "prevalence",
                    "allocations",
                    "admissions",
                    "admissions-audit",
                    "admissions-records",
                    "admissions-coverage",
                    "admissions-subsets",
                    "admissions-linked",
                    "reversals",
                    "sensitivity",
                    "replay",
                    "echo",
                    "units",
                ],
            )
    case = commands.add_parser(
        "certify-change", help="Recompute a calibration export and compile a new Lean edition"
    )
    case.add_argument("record", type=Path)
    case.add_argument("output", type=Path)
    case.add_argument("--lean", default="lean")
    for cmd in ("assign", "cohort"):
        p = commands.add_parser(
            cmd, help="Create paired study pages" if cmd == "assign" else "Check paired study returns"
        )
        p.add_argument("project", type=Path)
        p.add_argument("folder", type=Path)
        p.add_argument(
            "--plan", required=True, help="Paired study plan, including tanks, gauges, habitats, menu, windows, ceilings, rounding or overlap for separate reading"
        )
        if cmd == "assign":
            p.add_argument("--pairs", type=int, required=True)
            p.add_argument("--modes", nargs=2, required=True, metavar=("BASE", "COMPARISON"))
        else:
            p.add_argument("--blind", type=Path, help="Write outstanding review pages to a fresh folder")
    for cmd in ("study", "score"):
        p = commands.add_parser(cmd)
        p.add_argument("project", type=Path)
        p.add_argument(
            "--plan",
            required=True,
            help="temperature, mendel, expansion, drift, sensitivity, replay, echo, weights, reversals, scope-se2, scope-records, transfer or path to an examiner plan",
        )
        if cmd == "study":
            p.add_argument("output", type=Path)
            p.add_argument(
                "--mode",
                required=True,
                choices=study.TABLE_MODES
                + study.REPLAY_MODES
                + study.SOURCE_MODES
                + study.GUIDE_MODES
                + ("worked", "flat", "nested"),
            )
        else:
            p.add_argument("response", type=Path)
            review = p.add_mutually_exclusive_group()
            review.add_argument("--blind", type=Path, help="write an offline human review page")
            review.add_argument("--review", type=Path, help="include saved human judgments")
    args = parser.parse_args()
    try:
        with ExitStack() as stack:
            if args.command in (
                "serve",
                "assign",
                "study",
                "score",
                "cohort",
                "redraft",
                "review-orders",
                "compare-orders",
                "check",
                "build",
                "pack",
                "link",
                "inspect",
                "inputs",
                "citations",
                "shared-inputs",
                "premise-map",
                "bridge",
                "alternate",
                "counterexamples",
                "grid",
                "resolve-grid",
                "compare-models",
                "check-design",
                "check-run",
                "check-premises",
                "check-reviews",
                "replay",
                "review-pdf",
                "coverage",
            ):
                source = args.project
                if getattr(args, "add", False) and not source.is_dir():
                    raise ValueError("--add needs an edition folder, not an archive")
                if args.command == "review-pdf" and not source.is_file() and not (source / "atlas.config.json").exists():
                    raise ValueError(f"{source}: missing atlas.config.json. Check the atlas build for errors, complete it, and select its data folder before review-pdf.")
                args.project = stack.enter_context(project_source(source))
                if args.command in ("serve", "check"):
                    print(
                        f"Edition: {source if source.is_file() else args.project.resolve()}", file=sys.stderr
                    )
            dispatch(args)
    except subprocess.CalledProcessError as error:
        parser.error(f"Lean failed: {error.output}")
    except KeyboardInterrupt:
        return
    except (
        BadZipFile,
        OSError,
        ValueError,
        KeyError,
        IndexError,
        TypeError,
        EOFError,
        NotImplementedError,
    ) as error:
        parser.error(str(error))


def dispatch(args):
    if args.command == "reader-path":
        print(READER)
    elif args.command == "link":
        from .citation_links import citation_link

        print(citation_link(args.project, args.book, args.claim, index=args.id, route=args.route))
    elif args.command == "compare-link":
        from .citation_review import compare_link

        with project_source(args.original) as old, project_source(args.candidate) as new:
            result = compare_link(old, new, args.fragment, site=args.site, compile_sources=args.compile, lean=args.lean, cases=args.case)
        print(json.dumps(result, indent=2, ensure_ascii=False))
    elif args.command in ("case-study", "score-cases"):
        from . import case_study

        report = json.loads(args.comparison.read_bytes())
        if args.command == "case-study":
            page = study.standalone("cases", case_study.prepare(report))
            target = args.output
        else:
            review = json.loads(args.review.read_bytes()) if args.review else None
            result = case_study.score(report, json.loads(args.response.read_bytes()), review)
            if not args.blind:
                print(json.dumps(result, ensure_ascii=False, indent=2))
                return
            page = study.render_review(result)
            target = args.blind
        with target.open("x", encoding="utf-8") as file:
            file.write(page)
    elif args.command == "prepare-host":
        from .edition import prepare

        print(prepare(args.project, args.output))
    elif args.command == "check-host":
        from .edition import PreparedEdition

        count = PreparedEdition(args.directory, pin=args.pin).check_files()
        print(f"Checked {count} prepared project files.")
    elif args.command == "export-reader":
        from . import export_reader

        print(export_reader(args.output))
    elif args.command == "review-orders":
        from .order_review import review_orders

        review_orders(args.project, args.output)
    elif args.command == "compare-orders":
        from .order_review import compare_orders

        report = compare_orders(
            args.project, args.reviews, site=args.site, compile_sources=args.compile, lean=args.lean
        )
        print(json.dumps(report, indent=2, ensure_ascii=False))
    elif args.command == "premise-map":
        from .premise_map import premise_map

        result = premise_map(args.project, args.reviews, args.report, args.site, args.guide)
        print(json.dumps(result["counts"] if args.site else result, indent=2, ensure_ascii=False))
    elif args.command == "resolve-grid":
        from .resolve_grid import check

        output = check(args.project, json.loads(args.request.read_bytes()), args.compile, args.objects, args.lean,
                       args.source, args.rule_proof, save_guide=args.save_guide, title=args.title,
                       explanation=args.explanation, replay_answer=args.replay_answer)
        print(json.dumps(output, ensure_ascii=False, indent=2))
    elif args.command == "check-run" and (args.request is None or args.request.suffix.lower() == ".csv"):
        from .run_archive import check

        output = check(args.project, args.request, args.compile, args.objects, args.lean, args.source, args.save_guide)
        print(json.dumps(output, ensure_ascii=False, indent=2))
    elif args.command in ("check-design","check-run"):
        if args.command == "check-run" and args.save_guide:
            raise ValueError("Use a CSV log to save a portable guide")
        from .design import check

        output = check(args.project, json.loads(args.request.read_bytes()), args.compile, args.objects, args.lean, args.source, recorded=args.command=="check-run")
        print(json.dumps(output, ensure_ascii=False, indent=2))
    elif args.command == "compare-models":
        from .measurements import compile_measurement

        plan = json.loads(args.plan.read_bytes()) if args.plan else None
        guide = compile_measurement(args.project, plan, args.objects, args.lean)
        print(json.dumps(guide, ensure_ascii=False, indent=2))
    elif args.command == "grid":
        from .grids import compile_grid

        plan = json.loads(args.plan.read_bytes()) if args.plan else None
        guide = compile_grid(args.project, plan, args.objects, args.lean)
        print(json.dumps(guide, ensure_ascii=False, indent=2))
    elif args.command == "counterexamples":
        from .counterexamples import compile_cases

        cases = json.loads(args.cases.read_bytes()) if args.cases else None
        guide = compile_cases(args.project, cases, args.objects, args.lean)
        print(json.dumps(guide, ensure_ascii=False, indent=2))
    elif args.command in ("bridge", "alternate"):
        from .bridges import compile_bridge
        from .alternatives import compile_alternative

        compile_guide = compile_bridge if args.command == "bridge" else compile_alternative
        guide = compile_guide(
            args.project,
            json.loads(args.plan.read_bytes()) if args.plan else None,
            args.proof.read_text() if args.proof else None,
            args.objects,
            args.lean,
        )
        print(json.dumps(guide, ensure_ascii=False, indent=2))
    elif args.command == "check-reviews":
        from .review_targets import check_reviews

        print(json.dumps(check_reviews(args.project, args.reviews, args.report), indent=2, ensure_ascii=False))
    elif args.command == "check-premises":
        from .premises import check_premises

        print(
            json.dumps(check_premises(args.project, args.reviews, args.report), indent=2, ensure_ascii=False)
        )
    elif args.command == "shared-inputs":
        from .shared_inputs import shared_inputs

        print(json.dumps(shared_inputs(args.project, args.report), indent=2, ensure_ascii=False))
    elif args.command == "citations":
        from .citations import audit

        report = audit(
            args.project, arguments=args.arguments, chains=args.chains,
            objects=args.objects, lean=args.lean, site=args.site,
            check_joins=args.check_joins, import_paths=args.import_path,
        )
        print(json.dumps(report, indent=2, ensure_ascii=False))
    elif args.command == "replay":
        from .replay import replay

        print(
            json.dumps(
                replay(
                    args.project,
                    compile_sources=args.compile,
                    objects=args.objects,
                    lean=args.lean,
                    classify_inputs=args.classify_inputs,
                    scan_helpers=args.scan_helpers,
                    explain_helpers=args.explain_helpers,
                    check_calls=args.check_calls,
                    check_omissions=args.check_omissions,
                    check_results=args.check_results,
                    check_axioms=args.check_axioms,
                    import_paths=args.import_path,
                    isolate_modules=args.isolate_module,
                ),
                indent=2,
                ensure_ascii=False,
            )
        )
    elif args.command == "redraft":
        from .draft import redraft

        redraft(args.project, args.output)
        print(
            f"Open {(args.output/'editor.html').resolve().as_uri()} locally. This folder contains complete sources."
        )
    elif args.command == "draft":
        from .draft import draft

        draft(args.manuscript, args.output, lean_source=args.lean_source, resume=args.resume)
        print(f"Open {args.output.resolve().as_uri()} locally. This file includes complete source text.")
    elif args.command == "annotate":
        from .manuscript import annotate

        annotate(args.manuscript, args.plan, args.output, compile_sources=args.compile, lean=args.lean)
    elif args.command == "compare":
        from .manuscript import compare

        print(json.dumps(compare(args.project, args.candidate, args.file), ensure_ascii=False, indent=2))
    elif args.command == "check-comparison":
        from .unit_certificate import check_comparison

        checked = check_comparison(args.site)
        print(
            f"Checked three editions and {len(checked['comparison']['checks'])} comparison links without running Lean."
        )
    elif args.command == "compare-units":
        from .unit_review import compare_units

        report = compare_units(
            args.original,
            args.candidate,
            args.claim,
            args.site,
            transcribe=args.transcribe,
            compile_sources=args.compile,
            lean=args.lean,
        )
        print(json.dumps(report, ensure_ascii=False, indent=2))
    elif args.command == "compare-data":
        from .data_review import compare_data

        report = compare_data(args.project, args.candidate, args.file, edition=args.edition, lean=args.lean)
        print(json.dumps(report, ensure_ascii=False, indent=2))
    elif args.command == "inputs":
        from .inputs import inspect_inputs

        print(json.dumps(inspect_inputs(args.project, args.index), ensure_ascii=False, indent=2))
    elif args.command == "inspect":
        from .context import inspect_route

        report = inspect_route(args.project, args.index, args.route, bindings=args.bindings)
        if args.compile or args.objects:
            from .occurrence_types import infer, render

            paths = [args.route, *args.also]
            if args.bindings:
                paths.extend(item["route"] for item in report["bindings"].values() if item)
            if args.html and args.project.resolve() in args.html.resolve().parents:
                raise ValueError("Keep the report outside the project")
            kernel = infer(
                args.project, args.index, list(dict.fromkeys(paths)), compile_sources=args.compile,
                objects=args.objects, import_paths=args.import_path, lean=args.lean,
            )
            if kernel["packet"] != report["sha"]:
                raise ValueError("Selected edition changed during inspection")
            report["kernel"] = kernel
            if args.html:
                page = render(args.project, args.index, kernel)
                with args.html.open("x", encoding="utf-8") as file:
                    file.write(page)
        elif args.import_path or args.also or args.html:
            raise ValueError("Use --compile or --objects for kernel inspection")
        print(json.dumps(report, ensure_ascii=False, indent=2))
    elif args.command == "bounds":
        from .bounds import edition

        edition(json.loads(args.spec.read_bytes()), args.output, lean=args.lean)
    elif args.command in ("assign", "cohort"):
        from .cohort import assign, summarize

        plan = study.read_plan(args.plan)
        if args.command == "assign":
            assign(args.project, args.folder, plan, args.pairs, args.modes)
            print(f"Created {2*args.pairs} assigned pages in {args.folder}")
        else:
            print(json.dumps(summarize(args.project, args.folder, plan, args.blind), indent=2))
    elif args.command == "certify-change":
        from .change_case import certify

        certify(args.record, args.output, args.lean)
        print(args.output / "lean/Scenario.lean")
    elif args.command == "study":
        if args.project.resolve() in args.output.resolve().parents:
            raise ValueError("Keep the participant page outside the project")
        data = study.prepare(args.project, study.read_plan(args.plan), args.mode)
        with args.output.open("x", encoding="utf-8") as file:
            file.write(study.render(data))
    elif args.command == "score":
        result = study.score(args.project, study.read_plan(args.plan), json.loads(args.response.read_bytes()))
        if args.blind:
            if args.project.resolve() in args.blind.resolve().parents:
                raise ValueError("Keep the private review page outside the project")
            with args.blind.open("x", encoding="utf-8") as file:
                file.write(study.render_review(result))
        else:
            if args.review:
                study.apply_review(result, json.loads(args.review.read_bytes()))
            print(json.dumps(result, ensure_ascii=False, indent=2))
    elif args.command == "coverage":
        from .correspondence import changes, report

        def snapshot(folder):
            validate(folder, packets=True)
            books = json.loads((folder / "books.json").read_bytes())
            if not 0 <= args.book < len(books) or not all("correspondences" in x for x in books[args.book]["claims"]):
                raise ValueError("Select an article with per-link correspondence records")
            return report(books[args.book])

        result = snapshot(args.project)
        if args.previous:
            if args.previous.suffix == ".json":
                old = json.loads(args.previous.read_bytes())
            else:
                with project_source(args.previous) as previous:
                    old = snapshot(previous)
            if old["article"] != result["article"]:
                raise ValueError("Choose two editions of the same article")
            result["previous"] = old["edition"]
            result["previousTotals"] = old["totals"]
            result["changes"] = changes(old, result)
        if args.json:
            print(json.dumps(result, indent=2, ensure_ascii=False))
        else:
            print(result["edition"], result["totals"])
            for label, row in result["statements"].items():
                print(label, row["relation"], row["counts"], "target unmet" if row["unmet"] else "")
            for key, (before, after) in result.get("changes", {}).items():
                print(key, before, "->", after)
    elif args.command == "review-pdf":
        from . import review_pdf

        if args.add and (args.tex or args.lean):
            raise ValueError("--add takes PDFs made from the edition alone, without --tex or --lean: the project's own files stay out of what is shared")
        validate(args.project, refreshing_review=True)
        made = review_pdf.write(args.project, args.output, books=args.book, link=args.link, lean=args.lean, folder=args.folder, tex=args.tex)
        if args.add:
            review_pdf.add(args.project, made)
            validate(args.project)
        for name, path, counts in made:
            print(f"{path}: " + ", ".join(f"{n} {k.replace('_', ' ')}" for k, n in counts.items()))
    elif args.command == "figures":
        from .figures import add

        print(f"Added {add(args.project, args.plan)} figures.")
        validate(args.project, packets=True)
    elif args.command == "init":
        init(args.project, args.paper, example=args.example)
    elif args.command == "check":
        print(
            f"Checked {len(validate(args.project,packets=True))} project files including saved packet routes."
        )
    elif args.command == "build":
        build(args.project, args.output, report=args.report, judgments=args.judgments, guide=args.guide)
    elif args.command == "pack":
        pack(args.project, args.output, report=args.report, judgments=args.judgments, guide=args.guide, path_guide=args.path_guide)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            site = Path(tmp) / "site"
            build(args.project, site, report=args.report, judgments=args.judgments, guide=args.guide)
            handler = partial(SimpleHTTPRequestHandler, directory=str(site))
            with ReaderServer(("127.0.0.1", args.port), handler) as server:
                print(f"http://127.0.0.1:{server.server_port}/", flush=True)
                server.serve_forever()
