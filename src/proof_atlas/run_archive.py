"""Preserve an ordered instrument log and bind the raw lines to both fit certificates."""

import json
import re
from pathlib import Path

from . import recorded_run
from .replay import canonical, sha
from .transcription import DECIMAL_PARSER

HEADER = "label,reading,offset_limit,error_limit"
NAT = r"(?:0|[1-9][0-9]{0,9})"
ROW = re.compile(rf"({NAT}),(0|-?[1-9][0-9]{{0,9}}),({NAT}),({NAT})")


def parse(record, text):
    if not isinstance(text, str) or not text.endswith("\n"):
        raise ValueError("Use LF line endings and a final newline")
    header, *lines = text[:-1].split("\n")
    if header != HEADER or not 1 <= len(lines) <= 32:
        raise ValueError(f"Expected {HEADER} and 1 to 32 rows")
    readings = []
    bounds = None
    for n, line in enumerate(lines, 2):
        match = ROW.fullmatch(line)
        if not match:
            raise ValueError(f"Expected four canonical integers on line {n}")
        i, z, c, e = map(int, match.groups())
        if bounds is not None and bounds != (c, e):
            raise ValueError(f"Offset and error limits changed on line {n}")
        bounds = c, e
        readings.append([i, z])
    return dict(measurement=record["digest"], readings=readings, offset=c, error=e)


def omissions(record, request, windows=True):
    plan = record["plan"]
    values = {i: (z, z) for i, z in plan["observed"]}
    values.update({i: (a, b) for i, a, b in plan["differences"]})
    e = request["error"]
    result = {}
    for j, name in enumerate(("A", "B")):
        residuals = [z - values[i][j] for i, z in request["readings"]]
        result[name] = recorded_run.sensitivity(residuals, request["offset"], e)
        if windows:
            result[name]["windows"] = [[i, r - e, r + e] for i, r in enumerate(residuals, 2)]
    return result


def window_proof(c, e, sensitivity):
    script = Path(__file__).with_name("RunWindows.lean").read_text().replace("LIMIT", str(c))
    names = ["RunWindows.intersection", "RunWindows.selection"]
    for name, item in sensitivity.items():
        literal = ", ".join(f"({i}, {lo}, {hi})" for i, lo, hi in item["windows"])
        script += f"""
def windows{name} : List RunWindows.Window := [{literal}]

theorem data{name} : (runData.zipIdx 2).map (RunWindows.window model{name} {e}) = windows{name} :=
  by decide +kernel

theorem selected{name} (keep : Nat → Bool) (u : Int) :
    accepts model{name} (RunWindows.selected keep runData) u {e} ↔
      RunWindows.inside (RunWindows.meet (-{c},{c}) (windows{name}.filter (fun w => keep w.1))) u :=
  RunWindows.selection model{name} {e} (by decide) runData windows{name} data{name} keep u

theorem possible{name} (keep : Nat → Bool) :
    (∃ u, accepts model{name} (RunWindows.selected keep runData) u {e}) ↔
      let bounds := RunWindows.meet (-{c},{c}) (windows{name}.filter (fun w => keep w.1))
      bounds.1 ≤ bounds.2 := by
  simp only [selected{name}, RunWindows.inside]
  constructor
  · rintro ⟨u,hl,hu⟩
    omega
  · intro h
    exact ⟨_, Int.le_refl _, h⟩
"""
        names.extend(["data" + name, "selected" + name, "possible" + name])
    return script, names


def proof(record, request, result, text, sensitivity=None):
    script, names = recorded_run.proof(record, request, result)
    script += f"""
def runCSV : String := {json.dumps(text)}

def decodeRun (text : String) : Option (List ((Nat × Int) × Nat × Nat)) := do
{DECIMAL_PARSER}    let signed := fun (cs : List Char) =>
      match cs with
      | '-' :: tail => (decimal tail).map (fun n => -(n : Int))
      | _ => (decimal cs).map Int.ofNat
    let row := fun (line : List Char) => do
      let [i,z,c,e] := line.splitOn ',' | none
      return ((← decimal i, ← signed z), ← decimal c, ← decimal e)
    let header :: lines := text.toList.splitOn '\\n' | none
    guard (header == "{HEADER}".toList)
    guard (lines.getLast? == some [])
    lines.dropLast.mapM row

theorem transcription : decodeRun runCSV =
    some (runData.map (fun p => (p,{request["offset"]},{request["error"]}))) := by decide +kernel
"""
    names.append("transcription")
    if sensitivity is not None:
        script += Path(__file__).with_name("RunSensitivity.lean").read_text()
        names.append("RunSensitivity.complete")
        c, e = request["offset"], request["error"]
        for name, item in sensitivity.items():
            options = [opt["lines"] for opt in item["options"]]
            test = f'RunSensitivity.valid {item["minimum"]} {options} (RunSensitivity.missed {e} u 2 residuals{name})'
            witnesses = []
            for opt in item["options"]:
                v = f'({opt["offset"]} : Int)'
                witnesses.append(
                    f'(-({c} : Int) ≤ {v} ∧ {v} ≤ {c} ∧ RunSensitivity.missed {e} {v} 2 residuals{name} = {opt["lines"]})'
                )
            # Check one proposition at a time for long conjunctions.
            tactic = "decide +kernel"
            if len(witnesses) > 2:
                tactic = "repeat' first | apply And.intro | decide +kernel"
            script += f"""
def residuals{name} := runData.map (fun p => p.2 - model{name} p.1)

theorem minimum{name} (u : Int) (hl : -({c} : Int) ≤ u) (hu : u ≤ {c}) :
    {test} :=
  RunSensitivity.complete residuals{name} {c} {e} {item["minimum"]} {options} (by decide +kernel) u hl hu

theorem attainable{name} : {" ∧ ".join(witnesses)} := by {tactic}
"""
            names.extend(["minimum" + name, "attainable" + name])
        if "windows" in sensitivity["A"]:
            extra, checked = window_proof(c, e, sensitivity)
            script += extra
            names.extend(checked)
    return script, names


def entry(record, text, claims, extended=True, windows=True):
    from .design import report_source

    request = parse(record, text)
    result = recorded_run.resolve(record, request)
    sensitivity = omissions(record, request, windows) if extended else None
    raw, names = proof(record, request, result, text, sensitivity)
    script = report_source(raw, names)
    if (
        not isinstance(claims, list)
        or [c["name"] for c in claims] != names
        or any(
            not isinstance(c["type"], str)
            or not c["type"].strip()
            or not isinstance(c["axioms"], list)
            or set(c["axioms"]) - {"propext", "Classical.choice", "Quot.sound"}
            for c in claims
        )
    ):
        raise ValueError("Invalid run certificates")
    data = dict(
        csv=text,
        csv_sha256=sha(text.encode()),
        request=request,
        result=result,
        source=script,
        sha256=sha(script.encode()),
        claims=claims,
    )
    if extended:
        data["sensitivity"] = sensitivity
    return dict(data, digest=sha(canonical(data)))


def has_windows(stored):
    return "windows" in stored.get("sensitivity", {}).get("A", {})


def validate(guide):
    stored = guide["recorded"]
    if canonical(
        entry(
            guide["measurement"],
            stored["csv"],
            stored["claims"],
            "sensitivity" in stored,
            has_windows(stored),
        )
    ) != canonical(stored):
        raise ValueError("Archived instrument log mismatch")


def check(root, path, compile_proof, objects, lean, source, save_guide):
    from .bridges import run_comparison
    from .design import report_source
    from .premises import evidence
    from .reading_guides import attached_guide

    _, terms, report, _, _ = evidence(root, None)
    guide = attached_guide(json.loads((root / "atlas.config.json").read_bytes())["replayEvidence"])
    if not guide or "measurement" not in guide:
        raise ValueError("Missing measurement comparison")
    record = guide["measurement"]
    if path is None:
        if "recorded" not in guide:
            raise ValueError("Supply readings or an article with a recorded run")
        text = guide["recorded"]["csv"]
    else:
        text = path.read_bytes().decode("ascii")
    request = parse(record, text)
    result = recorded_run.resolve(record, request)
    output = dict(
        request, result=result, unit=record["plan"]["unit"], csv_sha256=sha(text.encode()), compiled=False
    )
    extended = path is not None or "sensitivity" in guide["recorded"]
    windows = path is not None or has_windows(guide["recorded"])
    if extended:
        output["sensitivity"] = omissions(record, request, windows)
    if not compile_proof:
        if objects or source or save_guide:
            raise ValueError("Use --compile to export a run or write Lean source")
        return output
    raw, names = proof(record, request, result, text, output.get("sensitivity"))
    script = report_source(raw, names)
    term = terms[guide["grid"]["index"]]
    data = run_comparison(root, terms, report, objects, lean, script, {term["module"]: term["hash"]})
    if canonical(data["original"]) != canonical(record["claims"]):
        raise ValueError("Fresh measurement differs from archive")
    stored = entry(record, text, data["design"], extended, windows)
    if path is None and canonical(stored) != canonical(guide["recorded"]):
        raise ValueError("Replayed readings differ from archive")
    if save_guide:
        with save_guide.open("x") as f:
            json.dump(dict(guide, recorded=stored), f, ensure_ascii=False, indent=2)
    if source:
        with source.open("x") as f:
            f.write(script)
    return dict(
        output,
        compiled=True,
        claims=stored["claims"],
        source_sha256=stored["sha256"],
        run_digest=stored["digest"],
        lean=report["lean"],
    )
