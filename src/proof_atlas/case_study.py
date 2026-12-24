"""Two passes over a trusted compare-link report. No answer key travels with the reader."""

from .concrete_cases import parse_cases
from .study import apply_review, digest, require, standalone

SIDES = ("before", "after")
LABELS = ("Original", "Candidate")
CHOICES = ("yes", "no", "unsure")


def prepare(report):
    definitions = report["definitions"]
    rows = definitions["cases"]
    require(isinstance(rows, list) and rows, "Supply a trusted comparison with concrete cases")
    require(report["before"]["name"] == report["after"]["name"], "Different declarations")
    passages = [report[s]["excerpt"] for s in SIDES]
    require(all(isinstance(text, str) and text.strip() for text in passages), "Missing manuscript excerpt")
    cards = []
    seen = set()
    for row in rows:
        inputs = row["inputs"]
        require(isinstance(inputs, list) and inputs, "Missing input tuple")
        (values,) = parse_cases([",".join(inputs)])
        require(list(map(str, values)) == inputs and values not in seen, "Repeated or noncanonical input")
        seen.add(values)
        domains = row["before"]["domains"]
        require(isinstance(domains, list) and len(domains) == len(inputs), "Wrong input count")
        for value, domain in zip(values, domains, strict=True):
            require(
                domain == "Rat" or (domain == "Nat" and value >= 0 and value.denominator == 1),
                "Invalid domain",
            )
        for side in SIDES:
            item = row[side]
            require(item["domains"] == domains == rows[0]["before"]["domains"], "Changed input domains")
            require(type(item["holds"]) is bool, "Invalid formal outcome")
            for key in ("test", "left", "right"):
                require(isinstance(item[key], str) and item[key].strip(), "Missing specialized expression")
        require(row["changed"] is (row["before"]["holds"] != row["after"]["holds"]), "Inconsistent outcome")
        cards.append(
            dict(
                inputs=inputs,
                propositions=[row[s]["left"] for s in SIDES],
                tests=[row[s]["test"] for s in SIDES],
            )
        )
    public = dict(title=report["before"]["title"], passages=passages, cards=cards)
    public["study"] = digest(["case-study/1", report, standalone("cases", public)])
    return public


def score(report, response, review=None):
    data = prepare(report)
    require(response["study"] == data["study"], "Response belongs to another comparison or reader")
    answers = response["answers"]
    require(isinstance(answers, list) and len(answers) == len(data["cards"]), "Incomplete case response")
    results = []
    counts = dict(
        initial_pairs=0,
        revised_pairs=0,
        gained=0,
        lost=0,
        initial_unsure=0,
        revised_unsure=0,
        initial_wrong=0,
        revised_wrong=0,
    )
    for i, (row, answer) in enumerate(zip(report["definitions"]["cases"], answers, strict=True), 1):
        require(isinstance(answer, dict) and answer["inputs"] == row["inputs"], "Changed input or order")
        expected = ["yes" if row[s]["holds"] else "no" for s in SIDES]
        marks = {}
        claim = report["before"]["title"] + " · Input (" + ", ".join(row["inputs"]) + ")"
        for phase in ("initial", "revised"):
            choices = answer[phase]
            require(
                isinstance(choices, list) and len(choices) == 2 and all(x in CHOICES for x in choices),
                "Expected two decisions per phase",
            )
            reason = answer["reasons"][phase]
            require(isinstance(reason, str) and reason.strip(), "Missing explanation")
            correct = [None if a == "unsure" else a == b for a, b in zip(choices, expected, strict=True)]
            marks[phase] = all(correct)
            counts[phase + "_pairs"] += int(all(correct))
            counts[phase + "_unsure"] += choices.count("unsure")
            counts[phase + "_wrong"] += correct.count(False)
            evidence = []
            for label, side in zip(LABELS, SIDES, strict=True):
                item = row[side]
                material = f'{label} · {report[side]["excerpt"]} Proposition {item["left"]}.'
                if phase == "revised":
                    material += f' Equivalent test {item["test"]}.'
                evidence.append(material)
            guide = (
                "Use only these excerpts and propositions. Credit a precise account of a missing definition "
                "or bound when the evidence is insufficient. A lucky guess alone earns no reasoning credit."
                if phase == "initial"
                else "Require the decisive bound or definition and a valid explanation of the equivalence. "
                "Passing the test gives the proposition by the reverse implication. Failure rules it out by "
                "the forward implication. Look for a limit on the interpretation of this input."
            )
            results.append(
                dict(
                    question=len(results) + 1,
                    case=i,
                    phase=phase,
                    claim=claim,
                    expected=expected,
                    choices=choices,
                    correct=correct,
                    pair=all(correct),
                    explanation=reason,
                    rubric=" ".join([*evidence, guide]),
                    explanation_credit=None,
                )
            )
        counts["gained"] += int(not marks["initial"] and marks["revised"])
        counts["lost"] += int(marks["initial"] and not marks["revised"])
    result = dict(
        study=data["study"],
        case_response=digest(response),
        results=results,
        counts=counts,
        scope="Pairs require two matches. Individual unsure responses have null correctness and are counted separately from wrong answers. Order, authorship and independence are unverified. Changes within one reader do not identify a causal effect.",
    )
    if review is not None:
        apply_review(result, review)
    return result
