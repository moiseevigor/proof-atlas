"""Recompute an edited calibration and compile a closed application of possibleChange."""

import hashlib
import json
from pathlib import Path
import re
from zipfile import ZipFile

from .bounds import decimal, literal, number
from .calibration import SOURCE

KEYS = "ablumvstq"


def calculate(inputs):
    if (
        not isinstance(inputs, dict)
        or set(inputs) != set(KEYS)
        or not all(
            isinstance(v, str)
            and re.fullmatch(r"-?[0-9]{1,18}(?:\.[0-9]{1,12})?", v)
            and decimal(number(v)) == v
            for v in inputs.values()
        )
    ):
        raise ValueError("Expected nine normalized calibration decimals")
    a, b, l, u, m, v, s, t, q = (number(inputs[k]) for k in KEYS)
    z = b - a - q
    # Intersect the interval for e with the translated interval for f.
    first, last = max(l, m - z), min(u, v - z)
    witness = None
    if first <= last and s <= z <= t:
        f = first + z
        witness = dict(x=decimal(a - first), y=decimal(b - f), e=decimal(first), f=decimal(f))
    low, high = max(b - a - t, b - a - v + l), min(b - a - s, b - a - m + u)
    bounds = [decimal(low), decimal(high)] if l <= u and m <= v and low <= high else None
    if (witness is not None) != (bounds is not None and low <= q <= high):
        raise ValueError("Inconsistent interval and witness calculation")
    return dict(schema="calibration/1", inputs=inputs, z=decimal(z), interval=bounds, witness=witness)


def theorem(record):
    with ZipFile(Path(__file__).with_name("calibration.zip")) as archive:
        base = archive.read("lean/Change.lean").removesuffix(b"\n#print axioms possibleChange\n")
    if hashlib.sha256(base).hexdigest() != SOURCE:
        raise ValueError("Unexpected calibration theorem")
    inputs = record["inputs"]
    values = "\n".join(f"    let {key} : Rat := {literal(number(inputs[key]))}" for key in KEYS)
    bounds = record["interval"]
    if bounds:
        low, high = (literal(number(x)) for x in bounds)
        target = f"{low} ≤ delta ∧ delta ≤ {high}"
    else:
        target = "False"
    interval = f"possible delta ↔ {target}"
    difference = f"b - a - q = {literal(number(record['z']))}"
    witness = record["witness"]
    if witness:
        conclusion = "fits q " + " ".join(f"({number(witness[k])})" for k in "xyef")
        proof = "unfold fits a b l u m v s t q\n    grind"
    else:
        conclusion = "¬ possible q"
        proof = "rw [result q]\n    unfold q\n    grind" if bounds else "rw [result q]\n    exact not_false"
    src = (
        base.decode()
        + f"""
theorem checkedScenario :
{values}
    let fits := fun (r x y e f : Rat) =>
      x + e = a ∧ y + f = b ∧ y - x = r ∧
      (l ≤ e ∧ e ≤ u) ∧ (m ≤ f ∧ f ≤ v) ∧
      (s ≤ f - e ∧ f - e ≤ t)
    let possible := fun (r : Rat) => ∃ x y e f, fits r x y e f
    (∀ delta : Rat, {interval}) ∧
    {difference} ∧
    {conclusion} := by
  intro a b l u m v s t q fits possible
  have result (r : Rat) : possible r ↔ {target.replace('delta','r')} := by
    refine Iff.trans (possibleChange a b l u m v s t r) ?_
    unfold a b l u m v s t
    grind
  refine ⟨result, ?_, ?_⟩
  · unfold a b q
    grind
  · {proof}
"""
    )
    return src, [interval, difference, conclusion]


def derive(statement, statements, index):
    record = statement["change_case"]
    if not isinstance(record, dict) or calculate(record.get("inputs")) != record:
        raise ValueError("Changed calibration result")
    a, b, l, u, m, v, s, t, q = (record["inputs"][k] for k in KEYS)
    bounds, witness = record["interval"], record["witness"]
    title = "Inconsistent error limits" if not bounds else "Feasible change" if witness else "Excluded change"
    text = f"Readings {a} and {b}. Signed errors lie in [{l}, {u}] and [{m}, {v}]. Their difference must lie in [{s}, {t}]."
    proof = f"The proposed change {q} requires an error difference of {record['z']}. "
    if bounds:
        proof += f"The full interval of possible changes is [{bounds[0]}, {bounds[1]}]. "
        if witness:
            proof += "Errors {e} and {f} give true values {x} and {y}.".format(**witness)
        else:
            proof += "The proposed change lies outside this interval."
    else:
        proof += "No change can satisfy all the limits."
    source, spans = theorem(record)
    meanings = [
        "All possible changes",
        "Required difference of signed errors",
        "Attaining values x, y, e and f" if witness else "No values realize this change",
    ]
    return (
        dict(
            kind="inference",
            title=title,
            text=text,
            proof=proof,
            scope="Lean checks the full rational interval and this proposal under the stated additive error model.",
            limit="The numbers come from an editable scenario. Calibration and physical applicability require independent evidence.",
            alignment=[dict(lean=k, meaning=v) for k, v in zip(spans, meanings, strict=True)],
            formal=dict(
                name="checkedScenario",
                module="Scenario",
                dependency="possibleChange",
                sha256=hashlib.sha256(source.encode()).hexdigest(),
            ),
        ),
        source,
    )


def certify(file, output, lean="lean"):
    from .manuscript import annotate
    import tempfile

    def unique(pairs):
        if len(dict(pairs)) != len(pairs):
            raise ValueError("Duplicate calibration field")
        return dict(pairs)

    raw = Path(file).read_bytes()
    if len(raw) > 4096:
        raise ValueError("Expected a small calibration record")
    record = json.loads(raw, object_pairs_hook=unique)
    statement = dict(id="scenario", number="1", change_case=record)
    fields, _ = derive(statement, None, 0)
    statement["excerpt"] = fields["text"] + "\n\n" + fields["proof"]
    body = ("# " + fields["title"] + "\n\n" + statement["excerpt"] + "\n").encode()
    digest = hashlib.sha256(body).hexdigest()
    plan = dict(
        key="scenario-" + digest[:24],
        name="Calibration check",
        file="scenario.md",
        sha256=digest,
        question="Which true changes fit these readings?",
        lead="A calculation with edited inputs.",
        groups=[[0, "Calibration check", "Check the proposed change against all three error limits."]],
        statements=[statement],
    )
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "scenario.md"
        path = src.with_suffix(".json")
        src.write_bytes(body)
        path.write_text(json.dumps(plan, ensure_ascii=False))
        annotate(src, path, output, compile_sources=True, lean=lean)
