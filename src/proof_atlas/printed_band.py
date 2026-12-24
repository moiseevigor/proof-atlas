"""Generate Lean source whose premises parse the original signed decimal strings."""

from pathlib import Path

from .bounds import literal, number


def predicate(text, mode, width, var, index):
    # The source contains the validated lexeme, including trailing zeros.
    value = number(text)
    scale = 10 ** len(text.partition(".")[2])
    twice = int(2 * scale * value)
    lo = "0" if width and twice == 0 else f"{literal(twice)} - 1"
    hi = f"{literal(twice)} + 1"
    even = mode == "nearest-even"
    op = "<" if even and int(text[-1]) % 2 else "≤"
    scaled = f"{2*scale} * {var}"
    statement = f'Printed{index}.band "{text}" {str(even).lower()} {str(width).lower()} {var}'
    return statement, f"{lo} {op} {scaled} ∧ {scaled} {op} {hi}"


def decode(source, index, names, expansions, existential):
    prefix = Path(__file__).with_name("PrintedBand.lean").read_text().replace("Printed", f"Printed{index}")
    if existential:
        # Keep the x constraints and the conclusion unchanged under the binders.
        parts = [f"({term})" if term else "_" for _, term in expansions[:-1]]
        change = f"  change ∃ {names} : α, " + " ∧ ".join(parts + ["_"])
    else:
        change = "\n".join(f"  change {term} at {binder}" for binder, term in expansions if term)
    source = source.replace(":= by\n", ":= by\n" + change + "\n", 1)
    return prefix + "\n" + source.replace("  grind\n", f"  grind (splits := {20+len(expansions)*4})\n")


def nearest_rule(first):
    """Provide one shared rule, compiled and indexed before the numerical tests."""
    folder = Path(__file__).parent
    source = (folder / "PrintedBand.lean").read_text() + (folder / "Nearest.lean").read_text()
    statement = dict(
        id="reportingRule",
        kind="theorem",
        number=str(first + 1),
        title="Which decimal is nearest?",
        text="A half-unit band describes exactly the values for which the printed decimal is a nearest grid point. Under ties to even, an odd final digit must beat every other grid point strictly. A half-width must also be nonnegative.",
        proof="Multiply by twice the decimal scale. The printed point is now an even integer p, and adjacent grid points are p − 2 and p + 2. A value y between p − 1 and p + 1 is at least as close to p as to either neighbor. Every further point lies farther away. Conversely, testing the two neighbors forces these bounds. At a midpoint the two last digits have opposite parity. Strict comparison removes the tie for the odd digit.",
        table=dict(
            caption="Two halfway comparisons at the tenths place",
            columns=["Underlying value", "Candidate", "Other nearest", "Ties to even"],
            rows=[["0.55", "0.5", "0.6", "0.6"], ["0.45", "0.5", "0.4", "0.4"]],
        ),
        assumptions="Use a common decimal scale. An interval includes both ties in the closed model. In the nearest-even model an even last digit permits ties.",
        scope="Lean proves the equivalence for every input string under the listed ordered field laws with decidable comparisons. A failed parse satisfies neither predicate. The distance comparison covers both directions at every positive whole number of grid steps.",
        limit="The comparison uses the same decimal parser on both sides. No publishing convention is inferred.",
        alignment=[
            dict(
                lean="Printed.band s tiesEven width x",
                meaning="The half-unit inequalities used in arithmetic",
            ),
            dict(
                lean="Printed.reported s tiesEven width x",
                meaning="Distance comparison with all competing grid points",
            ),
        ],
    )
    return statement, source, "parsedRule"


def use_nearest(statement, source, index):
    # The numerical modules import the very theorem shown in the article.
    _, body = source.split(f"end Printed{index}\n\n", 1)

    def replace(text):
        return text.replace(f"Printed{index}.band ", "Printed.reported ")

    body = replace(body).replace("OrderedRing α]", "OrderedRing α] [DecidableLE α]")
    for link in statement["alignment"]:
        predicate = replace(link["lean"])
        if predicate.startswith("Printed.reported "):
            # Trace the literal itself. Marking the whole proposition changes
            # the congruence proof produced by simp under existential binders.
            literal_text = predicate.split()[1]
            if source.count(literal_text) > 1:
                var = predicate.split()[-1]
                span = f"(let {var}Text := {literal_text}; {var}Text)"
                body = body.replace(predicate, predicate.replace(literal_text, span))
                link["lean"] = span
            else:
                link["lean"] = literal_text
    statement["rests_on"].append("reportingRule")
    statement[
        "assumptions"
    ] += " Each reported value must win the distance comparisons in the rounding theorem."
    body = body.replace(
        ":= by\n", ":= by\n  have bridge := @reportingRule α _ _ _ _ _ _ _\n  simp only [← bridge] at *\n", 1
    )
    return statement, "import Interval0\n\n" + body, "reportingRule"
