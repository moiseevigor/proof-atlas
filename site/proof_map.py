"""A bounded preview of the bundled powersReachOne proof, in kernel field order."""
import gzip
import json
from html import escape

FIELDS = {5: ("fn", "arg"), 6: ("domain", "body"), 7: ("domain", "body"),
          8: ("type", "value", "body"), 10: ("expr",), 11: ("expr",)}
STEPS = [
    ("Base case", "value/body/fn/fn/arg", "Start at 1. No steps are needed."),
    ("Induction", "value/body/fn/arg/body", "Halve the next power of two, then apply the induction hypothesis."),
    ("Power rule", "value/body/fn/arg/body/body/value/fn/arg/arg/arg/fn/fn",
     "Nat.pow_succ rewrites 2ᵏ⁺¹ as 2ᵏ × 2."),
]
READER = "/gallery/collatz/reader/#book=0&amp;claim=0&amp;mode=geometry&amp;view=tree&amp;id=0&amp;route="


def proof_map(site):
    with gzip.open(site / "gallery/collatz/reader/terms/0.gz") as packet:
        z = json.load(packet)
    nodes = {"value": z["value"]}
    edges = {}

    def expand(path):
        i = nodes[path]
        edges[path] = []
        for port, child in zip(FIELDS.get(z["kind"][i], ()), z["children"][i], strict=True):
            branch = path + "/" + port
            edges[path].append(branch)
            nodes[branch] = child

    # Always include the three stops. Spend the remaining space on the
    # largest folded branches, never counting shared storage as a single use.
    for _, target, _ in STEPS:
        path = "value"
        for field in target.split("/")[1:]:
            if path not in edges:
                expand(path)
            path += "/" + field
    if (z["name"] != "powersReachOne" or
            z["payloads"][nodes[STEPS[1][1]]].get("binderName") != "ih" or
            z["payloads"][nodes[STEPS[2][1]]].get("name") != "Nat.pow_succ"):
        raise ValueError("Check the landing page proof routes")
    while len(nodes) < 169:
        candidates = [p for p, i in nodes.items() if p not in edges and z["children"][i]]
        if not candidates:
            break
        expand(max(candidates, key=lambda p: int(z["expanded"][nodes[p]])))

    positions = {}
    leaves = len(nodes) - len(edges)
    depth = max(p.count("/") for p in nodes)
    slot = 0

    def layout(path):
        nonlocal slot
        if path in edges:
            ys = [layout(child) for child in edges[path]]
            y = sum(ys) / len(ys)
        else:
            y = 12 + slot * 272 / (leaves - 1)
            slot += 1
        positions[path] = (16 + 526 * path.count("/") / depth, y)
        return y

    layout("value")
    lines, dots, controls = [], [], []
    for path, (x, y) in positions.items():
        classes = " ".join(f"s{k}" for k, (_, dest, _) in enumerate(STEPS)
                           if dest == path or dest.startswith(path + "/") or path.startswith(dest + "/"))
        if path != "value":
            a, b = positions[path.rsplit("/", 1)[0]]
            mid = (a+x)/2
            lines.append(f'<path class="{classes}" d="M{a:.1f} {b:.1f}C{mid:.1f} {b:.1f} {mid:.1f} {y:.1f} {x:.1f} {y:.1f}"/>')
        dots.append(f'<circle class="{classes}" cx="{x:.1f}" cy="{y:.1f}" r="{2.6 if path in edges else 1.7}"/>')
    for k, (title, path, note) in enumerate(STEPS):
        x, y = positions[path]
        dots.append(f'<circle class="pin s{k}" cx="{x:.1f}" cy="{y:.1f}" r="6"/>')
        controls.append(f'<button aria-pressed="{str(k == 1).lower()}" data-href="{READER}{path}" '
                        f'data-reason="{escape(note)}">{title}</button>')
    count = int(z["expanded"][z["value"]])
    return f"""<figure class="proofMap" data-step="1">
<figcaption>Collatz · Powers of two <span>{count:,} occurrences</span></figcaption>
<svg viewBox="0 0 558 296" role="img" aria-label="Folded proof tree for powersReachOne. Highlighted paths follow the selected step.">
<g fill="none">{''.join(lines)}</g>{''.join(dots)}</svg>
<div class="steps" role="group" aria-label="Highlight a proof step">{''.join(controls)}</div>
<div class="selection"><p id="reason" aria-live="polite">{STEPS[1][2]}</p>
<a href="{READER}{STEPS[1][1]}">Inspect step →</a></div></figure>"""
