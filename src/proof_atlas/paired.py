"""A complete two-occasion binary panel observed only through its margins."""

import hashlib
import json
import re
from pathlib import Path

from .transcription import DECIMAL_PARSER

ROLES = ("total", "first", "second")


def check_lines(items, manuscript):
    by_id = {s["id"]: s for s in items}
    for claim in items:
        if "paired_counts" not in claim:
            continue
        counts(claim, by_id)
        for pick in claim["paired_counts"].values():
            item = by_id[pick["source"]]
            start = manuscript.starts[item["at"] - 1]
            if manuscript.text[start:].partition("\n")[0] != item["excerpt"]:
                raise ValueError("Select counts from complete manuscript lines")


def counts(statement, statements):
    picks = statement["paired_counts"]
    if not isinstance(picks, dict) or set(picks) != set(ROLES):
        raise ValueError("Select the cohort size and both positive counts")
    positions, values = set(), []
    for role in ROLES:
        pick = picks[role]
        if not isinstance(pick, dict) or set(pick) != {"source", "offset", "digits"}:
            raise ValueError("Expected a passage, character offset and digits")
        ref, offset, digits = (pick[k] for k in ("source", "offset", "digits"))
        if (
            not isinstance(ref, str)
            or ref == statement["id"]
            or ref not in statements
            or ref not in statement.get("rests_on", [])
            or type(offset) is not int
            or offset < 0
            or not isinstance(digits, str)
            or not re.fullmatch(r"0|[1-9][0-9]{0,9}", digits)
        ):
            raise ValueError("Use a cited passage and a whole unsigned decimal count")
        item = statements[ref]
        text = item["excerpt"]
        if re.search(r"[\x00-\x08\x0a-\x1f]", text):
            raise ValueError("Select one line per source passage")
        end = offset + len(digits)
        if (
            text[offset:end] != digits
            or re.search(r"[\w+−-]$|\d[.,/]$", text[:offset])
            or re.match(r"[\w%]|[.,/]\d", text[end:])
        ):
            raise ValueError("Select a complete integer in the cited excerpt")
        pos = (item["at"], offset)
        if pos in positions:
            raise ValueError("Select three separate count occurrences")
        positions.add(pos)
        values.append(int(digits))
    n, a, b = values
    if not 0 < n < 2**31 or max(a, b) > n:
        raise ValueError("Use a positive cohort below 2^31 with both counts within it")
    return n, a, b


def derive(statement, statements, index):
    n, a, b = counts(statement, statements)
    low, high = max(0, a - b), min(a, n - b)
    g0, g1 = b + low - a, b + high - a
    t0, t1 = low + g0, high + g1
    eq = f"p + l + g + z = {n} ∧ p + l = {a} ∧ p + g = {b}"
    picks = [statement["paired_counts"][k] for k in ROLES]
    lines = json.dumps([statements[p["source"]]["excerpt"] for p in picks], ensure_ascii=False)
    tokens = ", ".join(f'get {i} {p["offset"]} {len(p["digits"])}' for i, p in enumerate(picks))
    prefix = f"""    let lines := {lines}
{DECIMAL_PARSER}    let get := fun (i start size : Nat) =>
      decimal ((((lines[i]?).getD "").toList.drop start).take size)
    """
    read = ("Read the three selected decimal strings", f"([{tokens}] = [some {n}, some {a}, some {b}])")
    if statement.get("replacement_sensitivity"):
        return replacement(n, a, b, index, prefix, read)
    tests = [
        read,
        (
            "All and only possible histories",
            f"(∀ p l g z : Nat, {eq} ↔ {low} ≤ l ∧ l ≤ {high} ∧ p = {a} - l ∧ g = {b} + l - {a} ∧ z = {n-b} - l)",
        ),
        ("Exact gain range", f"(∀ g : Nat, (∃ p l z : Nat, {eq}) ↔ {g0} ≤ g ∧ g ≤ {g1})"),
        (
            "Exact number changing status",
            f"(∀ t : Nat, (∃ p l g z : Nat, {eq} ∧ t = l + g) ↔ {t0} ≤ t ∧ t ≤ {t1} ∧ t % 2 = {t0%2})",
        ),
    ]
    name = f"pairedCounts{index}"
    source = (
        f"theorem {name} :\n{prefix}"
        + " ∧\n    ".join(test for _, test in tests)
        + f""" := by
  dsimp only
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro p l g z
    omega
  · intro g
    constructor
    · rintro ⟨p,l,z,h⟩
      omega
    · intro h
      exact ⟨{b} - g, {a} + g - {b}, {n-a} - g, by omega⟩
  · intro t
    constructor
    · rintro ⟨p,l,g,z,h⟩
      omega
    · intro h
      let k := (t - {t0}) / 2
      exact ⟨{a-low} - k, {low} + k, {g0} + k, {n-b-low} - k, by dsimp [k]; omega⟩
"""
    )
    summary = (
        f"Exactly {g0} gained and {low} lost positive status. Exactly {t0} changed status."
        if low == high
        else f"Gains range from {g0} to {g1} and losses from {low} to {high}. The number changing status ranges from {t0} to {t1} in steps of two."
    )
    fields = dict(
        text=summary,
        proof=f"Choose a loss count l. Of the original {a} positives, {a} − l stay positive. Subtract that from {b} to find gains. Of the {n-b} final negatives, {n-b} − l were always negative. Each extra loss requires an extra gain.",
        assumptions=f"The same {n} units were classified once at each visit using the same two categories, with no missing records.",
        limit="These bounds concern recorded status. The counts do not establish pairing, measurement accuracy or a cause.",
        scope="Python locates the selected digits in the manuscript. Lean decodes them and checks both directions of the count formulas. The variables p, l, g and z count always positive, lost, gained and always negative units.",
        alignment=[dict(lean=test, meaning=label) for label, test in tests],
        formal=dict(
            name=name,
            module=f"PairedCounts{index}",
            dependency="Nat",
            sha256=hashlib.sha256(source.encode()).hexdigest(),
        ),
    )
    return fields, source


def replacement(n, a, b, index, prefix, read):
    delta = abs(a - b)
    eq = f"p+l+g+z+r={n} ∧ p+l+x={a} ∧ p+g+y={b} ∧ x≤r ∧ y≤r"
    tests = [
        read,
        (
            "Possible numbers changing among matched units",
            f"(∀ r t : Nat, r ≤ {n} → ((∃ p l g z x y : Nat, {eq} ∧ l+g=t) ↔ {a} ≤ {b}+t+r ∧ {b} ≤ {a}+t+r ∧ t+r ≤ {n} ∧ t ≤ {a}+{b} ∧ t+{a}+{b} ≤ 2*{n} ∧ (r > 0 ∨ t%2=({a}+{b})%2)))",
        ),
        (
            "Possible net changes among matched units",
            f"(∀ r : Nat, ∀ d : Int, r ≤ {n} → ((∃ p l g z x y : Nat, {eq} ∧ (g:Int)-l=d) ↔ (↑({b}-r) : Int) - ↑(min {a} ({n}-r)) ≤ d ∧ d ≤ (↑(min {b} ({n}-r)) : Int) - ↑({a}-r)))",
        ),
        (
            "When can every matched unit stay unchanged?",
            f"(∀ r : Nat, r ≤ {n} → ((∃ p z x y : Nat, p+z+r={n} ∧ p+x={a} ∧ p+y={b} ∧ x≤r ∧ y≤r) ↔ {delta} ≤ r))",
        ),
    ]
    tests.append(
        (
            "Which gains and losses can coexist?",
            f"(∀ r l g : Nat, (∃ p z x y : Nat, {eq}) ↔ l+g+r ≤ {n} ∧ l ≤ {a} ∧ g ≤ {b} ∧ l+{b} ≤ {n} ∧ g+{a} ≤ {n} ∧ {a}+g ≤ {b}+l+r ∧ {b}+l ≤ {a}+g+r)",
        )
    )
    name = f"replacementCounts{index}"
    source = (
        Path(__file__).with_name("Replacement.lean").read_text()
        + f"\ntheorem {name} :\n{prefix}"
        + " ∧\n    ".join(t for _, t in tests)
        + f""" := by
  dsimp only
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro r t hr
    exact SurveyOverlap.possible {n} {a} {b} r t (by decide) (by decide) hr
  · intro r d hr
    exact SurveyOverlap.net {n} {a} {b} r d (by decide) (by decide) hr
  · intro r hr
    exact SurveyOverlap.unchanged {n} {a} {b} r (by decide) (by decide) hr
  · exact SurveyOverlap.joint {n} {a} {b}
"""
    )
    fields = dict(
        text=(
            f"The positive count went from {a} to {b}. With fewer than {delta} replacements, at least one matched unit must have changed status. With {delta} or more, every matched unit could have stayed unchanged."
            if delta
            else "The positive counts agree. Every matched unit could have stayed unchanged for any number of replacements."
        ),
        proof=f"Let r units leave and r enter. The unmatched groups can explain at most r of the difference of {delta}. For each visit subtract the possible positives outside the matched group to bound its positive count. A loss and a gain together change two statuses without changing the net count. With replacements, one extra change can also be balanced by an unmatched unit.",
        assumptions=f"Each visit classified {n} distinct units using the same two categories. A replacement removes one unit and adds a different one. Only units present twice can change recorded status.",
        scope="Lean decodes the selected counts and proves the attainable ranges for every replacement count. The matched histories p, l, g, z are positive twice, lost, gained and negative twice. The positive counts x and y belong to units seen only at the first and only at the second visit.",
        limit="The totals do not determine the overlap. The two ranges describe separate quantities. Values chosen independently from them may be incompatible.",
        alignment=[dict(lean=test, meaning=label) for label, test in tests],
        formal=dict(
            name=name,
            module=f"ReplacementCounts{index}",
            dependency="SurveyOverlap.possible",
            sha256=hashlib.sha256(source.encode()).hexdigest(),
        ),
    )
    return fields, source
