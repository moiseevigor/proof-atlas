"""Specialize the cited equivalence in the two freshly compiled environments."""

from fractions import Fraction
from html import escape
import json
import os
from pathlib import Path
import re
import subprocess


def parse_cases(cases):
    result = []
    for case in cases:
        fields = case.split(",")
        if not all(re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", x) for x in fields):
            raise ValueError("A case needs comma-separated integers or fractions with positive denominator")
        row = tuple(Fraction(x) for x in fields)
        if row in result:
            raise ValueError("Repeated input after simplifying fractions")
        result.append(row)
    return result


def check(work, stage, entry, routes, cases, lean):
    module = entry["module"]
    name = entry["name"]
    simple = r"[A-Za-z_][A-Za-z_0-9]*"
    if not re.fullmatch(simple, module) or not all(
        re.fullmatch(simple + r"(?:\." + simple + ")*", n) for n in [name, *routes]
    ):
        raise ValueError("Concrete cases require simple Lean identifiers")
    template = Path(__file__).with_name("CheckCases.lean").read_text()
    source = template.replace("-- Import the replayed module here", "import " + module)
    local = ", ".join(f'"{n}".toName' for n in routes)
    for row in cases:
        pairs = ", ".join(f"({v.numerator}, {v.denominator})" for v in row)
        source += f'\nrun_meta do\n  ProofAtlasCases.checkInput "{name}".toName #[{pairs}] [{local}]\n'
    path = work / "CheckCases.lean"
    path.write_text(source)
    raw = subprocess.check_output(
        [lean, path.name], cwd=work, env=dict(os.environ, LEAN_PATH=str(stage)), stderr=subprocess.STDOUT
    )
    results = [json.loads(line) for line in raw.splitlines()]
    if len(results) != len(cases) or any(type(r["holds"]) is not bool for r in results):
        raise ValueError("Incomplete Lean case check")
    return results


def combine(cases, left, right):
    rows = []
    for args, a, b in zip(cases, left, right, strict=True):
        if a["domains"] != b["domains"]:
            raise ValueError("Input types changed between editions")
        rows.append(dict(inputs=list(map(str, args)), before=a, after=b, changed=a["holds"] != b["holds"]))
    return rows


def panel(rows, before, after):
    out = "<h2>Does the answer change?</h2>"
    if before["excerpt"] == after["excerpt"]:
        out += f'<blockquote>{escape(before["excerpt"])}</blockquote>'
    else:
        for label, entry in (("Original", before), ("Candidate", after)):
            out += f'<p><strong>{label}</strong> · {escape(entry["excerpt"])}</p>'
    out += "<p>Predict whether each test passes. Lean checks the right side, then uses the cited equivalence to prove or refute the left side. Agreement here leaves other inputs open.</p>"
    if any("Rat" in r["before"]["domains"] for r in rows):
        out += "<p><code>Rat.divInt a b</code> represents the exact fraction a/b for these inputs.</p>"
    for row in rows:
        title = ", ".join(row["inputs"])
        domains = ", ".join(row["before"]["domains"])
        verdict = "Different answers" if row["changed"] else "Same answer"
        out += f"<section><h3>Input ({escape(title)}) · {escape(domains)}</h3>"
        for side, label in (("before", "Original"), ("after", "Candidate")):
            item = row[side]
            out += f'<p>{label} test · <code>{escape(item["test"])}</code></p>'
        out += f"<details><summary>Check this input</summary><h3>{verdict}</h3>"
        for side, label in (("before", "Original"), ("after", "Candidate")):
            item = row[side]
            result = "Holds" if item["holds"] else "Does not hold"
            out += f"<strong>{label} · {result}</strong>"
            out += f'<p>Right side · <code>{escape(item["right"])}</code></p>'
            out += f'<p>Left side · <code>{escape(item["left"])}</code></p>'
            axioms = ", ".join(item["axioms"]) or "none"
            explanation = (
                "The right side holds, so the reverse implication proves the left side."
                if item["holds"]
                else "If the left side held, the forward implication would give the right side. The failed test rules that out."
            )
            out += f"<p>{explanation}</p><p><small>Proof axioms · {escape(axioms)}</small></p>"
        out += "</details></section>"
    return out
