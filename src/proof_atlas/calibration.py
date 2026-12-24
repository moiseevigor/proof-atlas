"""Bind the interactive model to the general theorem and its traced occurrences."""

import html
import json
import re

SOURCE = "e19b14422d63b4bcca7bb5829659b390a0ecb28a7e70aa883723d9ec7f87f1ba"
TESTS = ("l ≤ u", "m ≤ v", "s ≤ z", "z ≤ t", "m - u ≤ z", "z ≤ v - l")
WITNESSES = ("a - l", "a - (m - d)")


def render_change(statement, linked, claim, routes):
    values = statement["change_example"]
    formal = statement.get("formal", {})
    if not linked or not routes or formal.get("sha256") != SOURCE or formal.get("name") != "possibleChange":
        raise ValueError("Expected the traced possibleChange theorem")
    if (
        not isinstance(values, dict)
        or set(values) != set("ablumvstq")
        or not all(
            isinstance(v, str) and re.fullmatch(r"-?[0-9]{1,15}(?:\.[0-9]{1,12})?", v)
            for v in values.values()
        )
    ):
        raise ValueError("Supply nine exact calibration decimals")
    targets = []
    for span in (*TESTS, *WITNESSES):
        root = "type/" if span in TESTS else "value/"
        paths = [p for p in routes.get(span, {}) if p.startswith(root)]
        if not paths or (span in TESTS and len(paths) != 1):
            raise ValueError("Missing or ambiguous calibration trace")
        targets.append(paths[0])
    payload = dict(values=values, paths=targets, claim=claim, id=linked[0])
    return '<section data-change="' + html.escape(json.dumps(payload)) + '"></section>'
