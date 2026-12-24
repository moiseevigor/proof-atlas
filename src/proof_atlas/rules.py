"""Quantify unknown grid axes over their original Lean domains."""

from pathlib import Path


def rule(grid, request, result):
    missing = [i for i in range(len(grid["conditions"])) if i not in request["required"]]
    witness = None
    if result["no"]:
        witness = grid["results"][result["no"][0]]
    else:
        for point, row in zip(grid["plan"].get("probes", []), grid.get("probes", []), strict=True):
            if (
                not row["cells"][-1]["holds"]
                and all(row["cells"][j]["holds"] for j in request["required"])
                and all(k is None or k == v for k, v in zip(request["known"], point["values"], strict=True))
            ):
                witness = row
                break
    return dict(
        status="refuted" if witness else "open" if missing else "inherited",
        omitted=missing,
        witness=witness["name"] if witness else None,
    )


def source(grid, request, assessment, custom=None):
    plan = grid["plan"]
    axes = plan["axes"]
    known = request["known"]
    keep = request["required"]
    values = [
        "_" if k is None else "(" + a["choices"][k]["lean"] + ")" for a, k in zip(axes, known, strict=True)
    ]
    target = plan["target"]
    text = Path(__file__).with_name("Rule.lean").read_text()
    text += f'\ndef atlasQuestion : Prop := atlasRule% {target} [{", ".join(values)}] {keep}\n'
    status = assessment["status"]
    if custom is not None:
        if status != "open" or not custom.strip():
            raise ValueError("Supply a proof term only for an open rule")
        text += "theorem atlasAnswer : atlasQuestion :=\n" + custom + "\n"
    elif status == "open":
        return text + "run_meta AtlasRule.describe `atlasQuestion none\n"
    else:
        negative = status == "refuted"
        name = assessment["witness"]
        point = []
        if negative:
            if name.startswith("AtlasProbe"):
                point = plan["probes"][int(name.removeprefix("AtlasProbe"))]["values"]
            else:
                n = int(name.removeprefix("AtlasPoint"))
                for a in reversed(axes):
                    n, j = divmod(n, len(a["choices"]))
                    point.insert(0, j)
        positions = {c["route"].count("/body"): j for j, c in enumerate(grid["conditions"])}
        args, binders = [], []
        i = 0
        for pos in range(len(positions) + len(axes)):
            var = f"arg{pos}"
            if pos in positions:
                if positions[pos] not in keep:
                    continue
                if negative:
                    args.append("(by decide)")
                    continue
            else:
                axis, k = axes[i], known[i]
                i += 1
                if k is not None:
                    if not negative:
                        args.append(values[i - 1])
                    continue
                if negative:
                    v = point[i - 1]
                    choice = axis["choices"][v] if type(v) is int else v
                    args.append("(" + choice["lean"] + ")")
                    continue
            args.append(var)
            binders.append(var)
        text += (
            f"theorem atlasAnswer : {'¬ ' if negative else ''}atlasQuestion := by\n  unfold atlasQuestion\n"
        )
        if negative:
            text += f"  intro h\n  have bad := @h {' '.join(args)}\n  exact absurd bad (by decide)\n"
        else:
            text += f"  intro {' '.join(binders)}\n  exact @{target} {' '.join(args)}\n"
    return text + "run_meta AtlasRule.describe `atlasQuestion (some `atlasAnswer)\n"
