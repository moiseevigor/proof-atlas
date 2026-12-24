"""Opt-in replay of trusted self-contained sources or pinned native Lean modules."""

from contextlib import ExitStack
import gzip
import hashlib
import json
import re
from pathlib import Path
import subprocess
import tempfile
from zipfile import ZipFile

from . import axiom_routes, helpers, call_types, omissions, returned
from .lean import axiom_commands, compile_theorem, compile_module, module_index
from .project import validate
from .local_modules import compile_project, support_sources, header
from .roles import CLASSIFIER, LEGACY, checked_roles, classify_library, library_code


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def canonical(data):
    return json.dumps(data, sort_keys=True, ensure_ascii=False, allow_nan=False).encode()


def compare_packet(archived, fresh, name):
    """Compare every exported field, including JSON types, ignoring object key order."""
    for key in sorted(archived.keys() | fresh.keys()):
        if key not in archived or key not in fresh or canonical(archived[key]) != canonical(fresh[key]):
            raise ValueError(f"{name}: replay differs in packet field {key}")


def packet(root, index, term):
    data = gzip.decompress((root / f"terms/{index}.gz").read_bytes())
    if sha(data) != term["sha"]:
        raise ValueError("Archived packet changed during replay")
    return json.loads(data)


def source_jobs(root, terms):
    config = json.loads((root / "atlas.config.json").read_bytes())
    if not config.get("pins", {}).get("axioms"):
        raise ValueError("Source replay requires pinned axiom reports")
    ledger = json.loads((root / "axioms.json").read_bytes())
    if ledger["index"] != sha((root / "atlas.json").read_bytes()) or set(ledger["axioms"]) != {
        t["name"] for t in terms
    }:
        raise ValueError("Axiom ledger does not match the declaration index")
    jobs = []
    for i, term in enumerate(terms):
        name, module = term["name"], term["module"]
        if not name.isidentifier() or not module.isidentifier():
            raise ValueError(
                "Source replay requires self-contained modules. Use --objects for library projects"
            )
        data = (root / "lean" / (module + ".lean")).read_bytes()
        suffix = axiom_commands(module_index(terms, module)).encode()
        if not data.endswith(suffix) or b"\r" in data:
            raise ValueError(f"{name}: expected the starter's LF source with trailing axiom command")
        source = data.removesuffix(suffix)
        saved = packet(root, i, term)
        if saved["lean"] != source.decode().strip():
            raise ValueError(f"{name}: displayed source differs from the module")
        jobs.append((i, term, source, saved))
    return jobs, ledger["axioms"]


def annotations(root):
    path = root / "annotations.json"
    return json.loads(path.read_bytes()) if path.is_file() else None


def replay_sources(root, terms, lean, work, classify_inputs=False, catalog=None, stage=None):
    plan = annotations(root) if classify_inputs else None
    jobs, axioms = source_jobs(root, terms)
    results = []
    groups = {}
    for _, term, source, saved in jobs:
        module = term["module"]
        requests = groups.setdefault(module, {})
        requests[term["name"]] = (term["dep"], saved.get("trace", {}).get("spans", []))
    sources = {term["module"]: source.decode() for _, term, source, _ in jobs}
    support = support_sources(annotations(root) or {}, root / "lean")
    shared = (
        stage is not None
        or catalog is not None
        or bool(support)
        or any(header(src)[1] for src in sources.values())
    )
    compiled = (
        compile_project(sources, groups, support, lean, classify_inputs, catalog, stage) if shared else {}
    )
    for i, term, source, saved in jobs:
        name, module = term["name"], term["module"]
        requests = groups[module]
        path = work / (module + ".lean")
        spans = requests[name][1]
        if len(requests) == 1 and not shared:
            path.write_bytes(source)
            fresh = compile_theorem(
                path, name, term["dep"], lean=lean, spans=spans, classify_inputs=classify_inputs
            )
        else:
            if module not in compiled:
                path.write_bytes(source)
                compiled[module] = compile_module(path, requests, lean=lean, classify_inputs=classify_inputs)
            fresh = compiled[module].pop(name)
        compare_packet(saved, fresh["packet"], name)
        if sorted(axioms[name]) != sorted(fresh["axioms"]):
            raise ValueError(f"{name}: axiom report differs")
        if term["line"] != fresh["line"] or term["path"] != fresh["path"]:
            raise ValueError(f"{name}: declaration line or primary dependency route differs")
        results.append(
            dict(
                index=i,
                name=name,
                packet=term["sha"],
                source=sha(source),
                spans=len(spans),
                axioms=fresh["axioms"],
                archived_object=term["hash"],
                fresh_object=fresh["olean_sha"],
                object_identical=fresh["olean_sha"] == term["hash"],
            )
        )
        if classify_inputs:
            results[-1]["inputs"] = checked_roles(saved, fresh["roles"], plan, term.get("claim"))
    return results


def module_bytes(location, module):
    parts = module.split(".")
    for path in dict.fromkeys(
        [
            module + ".olean",
            "/".join(parts) + ".olean",
            parts[-1] + ".olean",
            "compiled/" + parts[-1] + ".olean",
        ]
    ):
        if isinstance(location, ZipFile):
            try:
                yield location.read(path)
            except KeyError:
                pass
        elif (location / path).is_file():
            yield (location / path).read_bytes()


def replay_objects(
    root,
    terms,
    lean,
    work,
    objects,
    *,
    classify_inputs=False,
    import_paths=(),
    isolate_modules=(),
    catalog=None,
):
    """Read immutable copies of only the named, digest-matched modules."""
    grouped = {}
    for i, t in enumerate(terms):
        module = t["module"]
        if not all(part.isidentifier() for part in module.split(".")) or any(
            c in t["name"] for c in "\t\r\n"
        ):
            raise ValueError("Invalid native module or declaration name")
        grouped.setdefault((module, t["hash"]), []).append(i)
    order = []
    lines = []
    with ExitStack() as stack:
        locations = [Path(p) if Path(p).is_dir() else stack.enter_context(ZipFile(p)) for p in objects]
        for j, ((module, digest), indices) in enumerate(grouped.items()):
            raw = next(
                (data for loc in locations for data in module_bytes(loc, module) if sha(data) == digest), None
            )
            if raw is None:
                raise ValueError(f"{module}: no compiled object matching {digest}")
            filename = f"module{j}.olean"
            (work / filename).write_bytes(raw)
            if classify_inputs:
                staged = (work / "indexed").joinpath(*module.split(".")).with_suffix(".olean")
                staged.parent.mkdir(parents=True, exist_ok=True)
                if staged.exists():
                    raise ValueError(f"{module}: conflicting module versions")
                staged.hardlink_to(work / filename)
            for i in indices:
                lines.append("\t".join([filename, terms[i]["name"], "0", "0"]))
                order.append(i)
    if catalog is not None:
        files = {m: f"module{j}.olean" for j, (m, _) in enumerate(grouped)}
        if len(files) != len(grouped):
            raise ValueError("Conflicting module hashes in helper scan")
        helpers.scan(work, files, lean, catalog)
    (work / "paths.tsv").write_text("\n".join(lines) + "\n")
    subprocess.check_output(
        [lean, "--run", Path(__file__).with_name("Export.lean")],
        cwd=work,
        text=True,
        stderr=subprocess.STDOUT,
    )
    if classify_inputs:
        roles = {}
        for isolated in (False, True):
            indices = [i for i, t in enumerate(terms) if (t["module"] in isolate_modules) == isolated]
            if indices:
                group = classify_library(work, [terms[i] for i in indices], lean, import_paths)
                roles.update(zip(indices, group, strict=True))
        plan = annotations(root)
    results = []
    for j, i in enumerate(order):
        term = terms[i]
        saved = packet(root, i, term)
        if classify_inputs:
            inputs = checked_roles(saved, roles[i], plan, term.get("claim"))
        saved.pop("lean", None)
        saved.pop("trace", None)
        fresh = json.loads((work / f"{j}.json").read_bytes())
        compare_packet(saved, fresh, term["name"])
        results.append(dict(index=i, name=term["name"], packet=term["sha"], object=term["hash"]))
        if classify_inputs:
            results[-1]["inputs"] = inputs
            if isolate_modules:
                results[-1]["environment"] = "isolated" if term["module"] in isolate_modules else "main"
    return sorted(results, key=lambda row: row["index"])


def replay(
    project,
    *,
    compile_sources=False,
    objects=(),
    lean="lean",
    classify_inputs=False,
    import_paths=(),
    isolate_modules=(),
    scan_helpers=False,
    explain_helpers=False,
    check_calls=False,
    check_omissions=False,
    check_results=False,
    check_axioms=False,
):
    if check_calls or check_omissions or check_results or check_axioms:
        classify_inputs = True
    if explain_helpers:
        scan_helpers = classify_inputs = True
    if isolate_modules and (not objects or not classify_inputs):
        raise ValueError("--isolate-module requires --objects and --classify-inputs")
    if import_paths and (not objects or not classify_inputs):
        raise ValueError("--import-path requires --objects and --classify-inputs")
    if bool(compile_sources) == bool(objects):
        raise ValueError("Choose either trusted source compilation or trusted compiled objects")
    root = Path(project).resolve()
    manifest = validate(root, packets=True)
    terms = json.loads((root / "atlas.json").read_bytes())
    if isolate_modules and not set(isolate_modules) < {t["module"] for t in terms}:
        raise ValueError("Expected a proper subset of the indexed modules for isolation")
    if not terms:
        raise ValueError("No formal declarations to replay")
    version = subprocess.check_output([lean, "--version"], text=True, stderr=subprocess.STDOUT).strip()
    if (
        "version 4.33.1," not in version
        or json.loads((root / "atlas.config.json").read_bytes()).get("lean") != "4.33.1"
    ):
        raise ValueError("Expected Lean 4.33.1 for both the project and the exporter")
    catalog = {} if scan_helpers else None
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        if compile_sources:
            results = replay_sources(
                root,
                terms,
                lean,
                work,
                classify_inputs,
                catalog,
                (
                    work / "indexed"
                    if explain_helpers or check_calls or check_omissions or check_results or check_axioms
                    else None
                ),
            )
        else:
            results = replay_objects(
                root,
                terms,
                lean,
                work,
                objects,
                classify_inputs=classify_inputs,
                import_paths=import_paths,
                isolate_modules=isolate_modules,
                catalog=catalog,
            )
        if check_axioms:
            axiom_routes.collect(root, work, terms, results, lean, import_paths, isolate_modules)
        if check_results:
            returned.collect(root, work, terms, results, lean, import_paths, isolate_modules)
        if check_omissions:
            omissions.collect(root, work, terms, results, lean, import_paths)
        if check_calls:
            call_types.collect(root, work, terms, results, lean, import_paths, isolate_modules)
        if scan_helpers:
            indexed = {t["name"] for t in terms}
            for i, term in enumerate(terms):
                results[i]["helpers"] = helpers.matches(packet(root, i, term), catalog, indexed)
        if explain_helpers:
            helpers.explain(root, work, terms, results, lean, import_paths, isolate_modules)
    if manifest != validate(root, packets=True):
        raise ValueError("Edition changed during replay")
    config = json.loads((root / "atlas.config.json").read_bytes())
    if "replayEvidence" in config:
        from .attachment import unpack

        manifest, _, _ = unpack(config, manifest)
    elif "chainEvidence" in config:
        from .chain_attachment import original_rows

        manifest, _ = original_rows(config, manifest)
    elif "occurrenceEvidence" in config:
        from .attachment import base_manifest

        manifest = base_manifest(manifest, config["occurrenceEvidence"]["original"].encode())
    return report_data("source" if compile_sources else "objects", version, manifest, terms, results)


def report_data(mode, version, manifest, terms, results, *, legacy=False):
    scope = {
        "source": "Recompiled source, archived expressions, source markers where present, axiom reports and primary dependency routes.",
        "objects": "Re-exported type and proof expressions from hash-matched compiled objects. Source compilation, marker traces and axiom reports were not checked.",
    }[mode]
    report = dict(
        mode=mode,
        lean=version,
        scope=scope,
        manifest_sha256=sha(canonical(manifest)),
        exporter_sha256=sha(Path(__file__).with_name("Export.lean").read_bytes()),
        declarations=len(results),
        modules=len({t["module"] for t in terms}),
        results=results,
    )

    if results and "axiom_routes" in results[0]:
        if "inputs" not in results[0]:
            raise ValueError("Missing import environment for axiom routes")
        report["axiom_checker_sha256"] = sha(axiom_routes.CHECKER.read_bytes())
        if mode == "objects":
            report["scope"] = "Re-exported type and proof expressions from hash-matched compiled objects. Source compilation and marker traces were not checked."
        report["scope"] += " Lean reported transitive axioms of direct references in each statement and proof. Their union matched the indexed axiom ledger."
    if results and "returned" in results[0]:
        if "inputs" not in results[0]:
            raise ValueError("Missing input classification for returned types")
        report["result_checker_sha256"] = sha(returned.CHECKER.read_bytes())
        report[
            "scope"
        ] += " Lean compared remaining quantified types by definitional equality and checked symbolic applications for unpaired outer inputs."
    if results and "omissions" in results[0]:
        if "inputs" not in results[0]:
            raise ValueError("Missing input classification for omissions")
        report["omission_checker_sha256"] = sha(omissions.CHECKER.read_bytes())
        report[
            "scope"
        ] += " Lean kernel checked individual deletions of unreferenced hypotheses in the identical outer binder prefix."
    if results and "call_types" in results[0]:
        if "inputs" not in results[0]:
            raise ValueError("Missing input classification for call types")
        report["call_checker_sha256"] = sha(call_types.CHECKER.read_bytes())
        report[
            "scope"
        ] += " Lean compared required and supplied argument types at selected citation references by definitional equality."
    if results and "helpers" in results[0]:
        report["helper_scanner_sha256"] = sha(helpers.SCANNER.read_bytes())
        report["scope"] += " Matched unindexed theorem and axiom names in staged objects only."
    if results and "helper_details" in results[0]:
        if "helpers" not in results[0] or "inputs" not in results[0]:
            raise ValueError("Missing helper or input inventory")
        report["helper_details_sha256"] = sha(helpers.DETAILS.read_bytes())
        report["scope"] += " Read helper declarations in the imported Lean environment."
    if mode == "source" and results and "inputs" in results[0]:
        report["classifier_sha256"] = sha((LEGACY if legacy else CLASSIFIER).read_bytes())
    if mode == "objects" and results and "inputs" in results[0]:
        modules = {t["module"] for t in terms}
        if "environment" in results[0]:
            separate = {
                t["module"] for t, r in zip(terms, results, strict=True) if r["environment"] == "isolated"
            }
            if not separate or not separate < modules:
                raise ValueError("Invalid classification environments")
            report["isolated_modules"] = sorted(separate)
            scripts = [library_code(group, legacy=legacy) for group in (modules - separate, separate)]
            report["classifier_sha256"] = sha(canonical(scripts))
            report["scope"] += " Classified inputs in two separate Lean environments."
        else:
            report["classifier_sha256"] = sha(library_code(modules, legacy=legacy).encode())
            report["scope"] += " Classified inputs in a shared Lean environment."
        report["scope"] += (
            " Supporting imports are trusted separately and their versions "
            "are not checked against the article."
        )
    return report


def check_metadata(terms, config, manifest, report):
    mode, version, rows = report["mode"], report["lean"], report["results"]
    if (
        not terms
        or mode not in ("source", "objects")
        or not isinstance(rows, list)
        or len(rows) != len(terms)
    ):
        raise ValueError("Invalid replay mode or declaration count")
    if config.get("lean") != "4.33.1" or not re.fullmatch(
        r"Lean \(version 4\.33\.1, [A-Za-z0-9._, +()-]+\)", version
    ):
        raise ValueError("Unexpected replay compiler")
    for legacy in (False, True):
        if canonical(report) == canonical(report_data(mode, version, manifest, terms, rows, legacy=legacy)):
            return legacy
    raise ValueError("Replay metadata does not match this edition and exporter")


def checked_report(root, manifest, report):
    """Match an unsigned report against validated data. No Lean execution."""
    terms = json.loads((root / "atlas.json").read_bytes())
    config = json.loads((root / "atlas.config.json").read_bytes())
    if "chainEvidence" in config and "replayEvidence" not in config:
        from .chain_attachment import original_rows

        manifest, _ = original_rows(config, manifest)
    legacy = check_metadata(terms, config, manifest, report)
    mode, rows = report["mode"], report["results"]
    if mode == "source":
        jobs, axioms = source_jobs(root, terms)
    plan = annotations(root) if "classifier_sha256" in report else None
    indexed = {t["name"] for t in terms}
    modules = {t["module"] for t in terms}
    if mode == "source" and "helper_scanner_sha256" in report:
        modules.update(support_sources(annotations(root) or {}, root / "lean"))
    if "axiom_checker_sha256" in report:
        ledger = axiom_routes.ledger(root, terms)
    steps = call_types.selected(root, terms) if "call_checker_sha256" in report else None
    if steps is not None and not any(steps):
        raise ValueError("No cited proof references to check")
    for i, (term, row) in enumerate(zip(terms, rows)):
        name = term["name"]
        expected = dict(index=i, name=name, packet=term["sha"])
        if mode == "objects":
            expected.update(object=term["hash"])
            if "isolated_modules" in report:
                expected["environment"] = (
                    "isolated" if term["module"] in report["isolated_modules"] else "main"
                )
        else:
            _, _, source, saved = jobs[i]
            fresh = row["fresh_object"]
            if not re.fullmatch("[0-9a-f]{64}", fresh) or sorted(row["axioms"]) != sorted(axioms[name]):
                raise ValueError(f"{name}: invalid object digest or replay axioms")
            expected.update(
                source=sha(source),
                spans=len(saved.get("trace", {}).get("spans", [])),
                axioms=row["axioms"],
                archived_object=term["hash"],
                fresh_object=fresh,
                object_identical=fresh == term["hash"],
            )
        if "classifier_sha256" in report:
            if mode == "objects":
                saved = packet(root, i, term)
            expected["inputs"] = checked_roles(saved, row["inputs"], plan, term.get("claim"), legacy=legacy)
        if "axiom_checker_sha256" in report:
            deps = {c: g["axioms"] for g in row["axiom_routes"]["groups"] for c in g["names"]}
            expected["axiom_routes"] = axiom_routes.checked(saved, ledger[name], deps)
        if "result_checker_sha256" in report:
            expected["returned"] = returned.checked(returned.boundary(saved), row["returned"])
        if "omission_checker_sha256" in report:
            expected["omissions"] = omissions.checked(
                omissions.candidates(saved, expected["inputs"]), row["omissions"]
            )
        if "helper_scanner_sha256" in report:
            expected["helpers"] = helpers.checked(packet(root, i, term), row["helpers"], modules, indexed)
        if "helper_details_sha256" in report:
            expected["helper_details"] = [
                helpers.details(root, h, item)
                for h, item in zip(expected["helpers"], row["helper_details"], strict=True)
            ]
        if steps is not None:
            expected["call_types"] = call_types.checked(steps[i], row["call_types"])
        if canonical(row) != canonical(expected):
            raise ValueError(f"{name}: replay result does not match archive")
    return report
