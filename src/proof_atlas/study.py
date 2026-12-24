"""Build offline reading tasks and check responses against a separate examiner plan."""

import gzip
import hashlib
import html
import json
from pathlib import Path

from . import READER
from .context import logical_context
from .bounds import number
from .project import validate
from .tracing import source_routes

ASSETS = Path(__file__).with_name("study")
MODES = ("article", "lean", "geometry")
TABLE_MODES = (*MODES, "linked")
SOURCE_MODES = ("paths", "shared")
REPLAY_MODES = ("labels", "scope")
WEIGHT_MODES = ("linked", "worked")
GUIDE_MODES = ("located", "guided")
TREE_MODES = ("geometry", *GUIDE_MODES, *WEIGHT_MODES, *REPLAY_MODES)
VERDICTS = ("supported", "unsupported", "unsure")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(value):
    return hashlib.sha256(json.dumps(value, ensure_ascii=False, sort_keys=True).encode()).hexdigest()


def read_plan(name):
    path = (
        ASSETS / (name + ".json")
        if name
        in (
            "temperature",
            "mendel",
            "expansion",
            "drift",
            "sensitivity",
            "replay",
            "echo",
            "weights",
            "reversals",
            "scope-se2",
            "scope-records",
            "transfer",
            "tanks",
            "gauges",
            "habitats",
            "menu",
            "windows",
            "ceilings",
            "rounding",
            "overlap",
        )
        else Path(name)
    )
    plan = json.loads(path.read_text())
    if "protocol" in plan:
        from .assessment import plan_from_records

        return plan_from_records(plan)
    return plan


def focus_node(packet, route):
    return logical_context(packet, route)["node"]


def replay_passages(project, manifest, plan, mode):
    """Use the same unsigned reports in both conditions. Keep omitted scope text private."""
    from .replay import checked_report

    require(len(plan["formal"]) == 1, "Select one declaration for the replay comparison")
    anchor = plan["formal"][0]
    reports = plan["reports"]
    require(len(reports) == 2, "Expected two replay reports")
    passages = []
    for expected, report, label in zip(
        ("objects", "source"), reports, ("Compiled object re-exported", "Source recompiled"), strict=True
    ):
        checked_report(project, manifest, report)
        require(report["mode"] == expected, "Expected object replay followed by source replay")
        row = report["results"][anchor["index"]]
        quote = f'Unsigned replay report · {label} · {row["name"]}.'
        if mode == "scope":
            quote += " " + report["scope"]
        passages.append(
            dict(quote=quote, edition=digest(report), source=report["manifest_sha256"], claim=row["name"])
        )
    return passages


def citation_paths(project, plan):
    """Check the selected subgraph against the book even in the prose condition."""
    books = json.loads((project / "books.json").read_bytes())
    keys = [p["key"] for p in plan["passages"]]
    require(len(set(keys)) == len(keys), "Select one passage per statement")
    positions = {key: i for i, key in enumerate(keys)}
    edges = []
    for i, key in enumerate(keys):
        book_id, index = map(int, key.split("-"))
        book = books[book_id]
        statement = (book["claims"] + book["passages"])[index]
        for target in statement["cites"]:
            cited = f"{book_id}-{target}"
            if cited in positions:
                edges.append([i, positions[cited]])
    edges.sort()
    require(edges and digest(edges) == digest(plan["edges"]), "Changed citation graph")
    return edges


def guide_material(project, plan, mode):
    """Match the editorial selection to a traced occurrence in the study."""
    from .reading_guides import attached_guide

    evidence = json.loads((project / "atlas.config.json").read_bytes()).get("replayEvidence", {})
    guide = attached_guide(evidence)
    require(
        guide and guide["entries"] and digest(guide) == plan["guide_sha256"],
        "Missing or changed reading guide",
    )
    books = json.loads((project / "books.json").read_bytes())
    terms = json.loads((project / "atlas.json").read_bytes())
    cards = []
    for entry in guide["entries"]:
        anchors = []
        for i, anchor in enumerate(plan["formal"]):
            b, c = map(int, anchor["key"].split("-"))
            book = books[b]
            statement = (book["claims"] + book["passages"])[c]
            if (
                book["file"] == entry["article"]
                and statement["id"] == entry["statement"]
                and terms[anchor["index"]]["name"] == entry["declaration"]
                and anchor.get("require_trace")
            ):
                anchors.extend((i, f) for f in anchor["focus"] if f["route"] == entry["route"])
        require(len(anchors) == 1, "Guide needs one traced study occurrence per note")
        term, focus = anchors[0]
        card = dict(
            term=term,
            route=focus["route"],
            span=focus["span"],
            **{k: entry[k] for k in ("article", "start", "end", "quote")},
        )
        if mode == "guided":
            card.update(explanation=entry["explanation"], question=entry["question"])
        cards.append(card)
    return cards


def prepare(project, plan, mode):
    """Only copy reviewed passages and the evidence allowed in this condition."""
    require("protocol" not in plan, "Separate reading requires assign and cohort")
    if "binding" in plan:
        from .binding_study import prepare as prepare_bindings

        return prepare_bindings(project, plan, mode)
    modes = TABLE_MODES if "table_key" in plan else MODES
    multiple = "edges" in plan
    if "weight_steps" in plan:
        require(
            plan["weight_steps"] is True and "table_key" in plan and not multiple and "reports" not in plan,
            "Weight study requires a traced table",
        )
        modes = WEIGHT_MODES
    if multiple:
        require(
            not plan["formal"] and "table_key" not in plan and "reports" not in plan,
            "Citation study requires article passages alone",
        )
        modes = ("article", *SOURCE_MODES)
    if "reports" in plan:
        require("table_key" not in plan, "Replay comparison requires a separate study")
        modes = REPLAY_MODES
    if "guide_sha256" in plan:
        require(
            not multiple and "reports" not in plan and "table_key" not in plan, "Use a separate guide study"
        )
        modes = GUIDE_MODES
    cite_steps = any("steps" in task for task in plan["tasks"])
    if cite_steps:
        from .step_study import occurrences

        occurrences(plan)
        modes = tuple(m for m in modes if m in TREE_MODES)
    require(mode in modes, "Unknown study mode")
    project = Path(project)
    manifest = validate(project, packets=True)
    ed = json.loads((project / "read/editions.json").read_text())
    terms = json.loads((project / "atlas.json").read_text())
    passages = []
    for passage in plan["passages"]:
        key = passage["key"]
        require(key in ed and "html" in ed[key], "Unknown passage")
        entry = ed[key]
        require(entry["html"] == passage["html"], f"Changed passage edition {key}")
        fragment = (project / "read" / (key + ".html")).read_text()
        quote = passage["quote"]
        escaped = html.escape(quote)
        matched = fragment.startswith(f"<p>{escaped}</p>") if multiple else fragment.count(escaped) == 1
        require(quote.strip() and matched, f"Missing or ambiguous quotation {key}")
        passages.append(
            {"quote": quote, "edition": entry["html"], "source": entry["source"], "claim": entry["claim"]}
        )
    require(len(passages) >= 2, "Supply at least two passages")
    require(len({p["quote"] for p in passages}) == len(passages), "Duplicate passage")
    formal = []
    table = None
    for anchor in plan["formal"]:
        index = anchor["index"]
        require(
            type(index) is int and index >= 0 and index in ed[anchor["key"]]["links"], "Unlinked declaration"
        )
        term = terms[index]
        require(term["sha"] == anchor["sha"], "Changed packet edition")
        packet = json.loads(gzip.decompress((project / f"terms/{index}.gz").read_bytes()))
        require(
            anchor["key"] in {p["key"] for p in plan["passages"]},
            "Formal evidence outside the selected claims",
        )
        require(anchor["focus"], "Missing occurrence anchors")
        traced = source_routes(packet) if "trace" in packet else {}
        if anchor.get("require_trace"):
            require(traced, "This plan requires source traces")
        public_focus = []
        for focus in anchor["focus"]:
            route = focus["route"]
            context = logical_context(packet, route)
            node = context["node"]
            public_focus.append(dict(span=focus["span"], **context))
            require(packet["lean"].count(focus["span"]) == 1, "Missing or ambiguous Lean span")
            require(type(focus["node"]) is int and node == focus["node"], "Changed expression occurrence")
            if traced:
                require(
                    traced.get(focus["span"], {}).get(route) == node,
                    "Source span does not trace to the requested occurrence",
                )
        if "table_key" in plan and plan["table_key"] == anchor["key"]:
            from .starter import table_routes

            require(table is None and traced, "Expected one traced table declaration")
            annotations = json.loads((project / "annotations.json").read_bytes())
            statements = annotations["statements"]
            matches = [s for s in statements if s["id"] == term["claim"]]
            require(len(matches) == 1 and "table" in matches[0], "Missing annotated table")
            statement = matches[0]
            paths = table_routes(statement, traced)
            require(
                paths and set(paths.values()) <= {f["route"] for f in public_focus}, "Missing table focus"
            )
            if plan.get("weight_steps"):
                from .starter import render_weights

                require(statement.get("explain_weights") is True, "Missing weight checks")
                steps = [e for e in statement["alignment"] if "weight_step" in e]
                weight_routes = [p for e in steps for p in traced[e["lean"]] if p.split("/")[0] == "type"]
                require(set(weight_routes) <= {f["route"] for f in public_focus}, "Missing weight focus")
                worked = render_weights(statement, 0, index, traced)
            source = statement["table"]
            table = dict(
                columns=source["columns"],
                rows=source["rows"],
                caption=plan.get("table_caption", source["caption"]),
            )
            links = dict(
                term=len(formal), cells=[dict(row=i, col=j, route=route) for (i, j), route in paths.items()]
            )
        if mode != "article":
            record = {"name": term["name"], "lean": packet["lean"], "sha": term["sha"]}
            if mode in TREE_MODES:
                record.update(packet=packet, focus=public_focus, path=term["path"], traced=bool(traced))
            formal.append(record)
    require(formal or multiple or mode == "article", "Missing formal evidence")
    if mode in REPLAY_MODES:
        passages.extend(replay_passages(project, manifest, plan, mode))
    questions = []
    for task in plan["tasks"]:
        require(task["expected"] in VERDICTS[:2] and task["rubric"].strip(), "Missing examiner judgment")
        require(
            task["citations"] and all(type(i) is int and 0 <= i < len(passages) for i in task["citations"]),
            "Invalid citation key",
        )
        if multiple:
            require(len(set(task["citations"])) == len(task["citations"]), "Repeated citation key")
        questions.append(task["claim"])
    require(questions and len(questions) == len(set(questions)), "Missing or duplicate question")
    public = dict(
        context=plan.get("context", ""),
        title=plan["title"],
        mode=mode,
        passages=passages,
        formal=formal,
        questions=questions,
    )
    if cite_steps:
        public["citeSteps"] = True
    if mode in GUIDE_MODES:
        public["notes"] = guide_material(project, plan, mode)
    if multiple:
        edges = citation_paths(project, plan)
        public["multiple"] = True
        if mode in SOURCE_MODES:
            public["edges"] = edges
    if "table_key" in plan:
        require(table is not None, "Unknown table anchor")
        public["table"] = table
        if mode in WEIGHT_MODES:
            public["tableLinks"] = links
        if mode == "worked":
            public["worked"] = worked
            links["cells"].extend(dict(route=p) for p in weight_routes)
    if any("quantity" in task for task in plan["tasks"]):
        public["quantities"] = []
        for task in plan["tasks"]:
            if "quantity" not in task:
                public["quantities"].append(None)
                continue
            field = task["quantity"]
            require(isinstance(field["prompt"], str) and field["prompt"].strip(), "Missing quantity prompt")
            quantity_number(field["value"])
            public["quantities"].append(field["prompt"])
    public["study"] = digest([render(public), plan])
    return public


def render(data):
    return standalone("bindings" if "binding" in data else "page", data)


def standalone(name, data):
    page = (ASSETS / (name + ".html")).read_text()
    script = (ASSETS / (name + ".js")).read_text()
    if name == "page":
        if data.get("mode") == "assessment":
            script += "\nbyId('condition').textContent = 'New cases · Reader closed'"
        if data.get("mode") in REPLAY_MODES:
            script += "\nbyId('condition').textContent = 'Article, Lean and geometry'"
        selector = "multiple.js" if data.get("multiple") else "single.js"
        script = script.replace("/*SELECTOR*/", (ASSETS / selector).read_text())
        quantity = (ASSETS / "quantity.js").read_text() if "quantities" in data else ""
        script = script.replace("/*QUANTITY*/", quantity)
    style = (ASSETS / "study.css").read_text()
    if name == "judgment":
        style += "\n" + (ASSETS / "judgment.css").read_text()
    if name == "bindings":
        style += "\n" + (ASSETS / "bindings.css").read_text()
    if data.get("citeSteps"):
        style += "\n" + (ASSETS / "steps.css").read_text()
        script += "\n" + (ASSETS / "steps.js").read_text()
    if "table" in data:
        style += "\n" + (ASSETS / "table.css").read_text()
        script += "\n" + (ASSETS / "table.js").read_text()
    if "notes" in data:
        script += "\n" + (ASSETS / "guide.js").read_text()
    if "worked" in data:
        script += "\n" + (ASSETS / "worked.js").read_text()
    if data.get("mode") in TREE_MODES:
        script = (READER / "public/term.js").read_text() + "\n" + script
    encoded = json.dumps(data, ensure_ascii=False).replace("<", "\\u003c")
    return page.replace("/*STYLE*/", style).replace("/*SCRIPT*/", script).replace("/*DATA*/", encoded)


def quantity_number(text):
    require(isinstance(text, str) and len(text) <= 64, "Expected a short decimal response")
    return number(text.replace(",", "."))


def score(project, plan, response):
    return score_prepared(prepare(project, plan, response["mode"]), plan, response)


def score_prepared(data, plan, response):
    require(response["mode"] == data["mode"], "Wrong condition")
    require(response["study"] == data["study"], "Response belongs to another edition or mode")
    answers = response["answers"]
    require(isinstance(answers, list) and len(answers) == len(plan["tasks"]), "Incomplete response")
    if "binding" in data:
        from .binding_study import score as score_bindings

        return score_bindings(data, plan, answers)
    if data.get("citeSteps"):
        from .step_study import occurrences, score_steps

        positions = occurrences(plan)
    results = []
    for i, (task, answer) in enumerate(zip(plan["tasks"], answers, strict=True)):
        verdict = answer["verdict"]
        citation = answer["citation"]
        explanation = answer["explanation"]
        require(verdict in VERDICTS, "Unknown verdict")
        if data.get("multiple"):
            require(
                isinstance(citation, list)
                and citation
                and all(type(j) is int and 0 <= j < len(data["passages"]) for j in citation)
                and len(set(citation)) == len(citation),
                "Invalid passage set",
            )
            chosen, required = set(citation), set(task["citations"])
            localized = chosen == required
            cited = [data["passages"][j] for j in sorted(chosen)]
        else:
            require(
                type(citation) is int and 0 <= citation < len(data["passages"]), "Invalid passage selection"
            )
            localized = citation in task["citations"]
            cited = data["passages"][citation]
        require(isinstance(explanation, str) and explanation.strip(), "Missing explanation")
        results.append(
            dict(
                question=i + 1,
                claim=task["claim"],
                verdict=verdict,
                correct=verdict == task["expected"],
                localized=localized,
                cited=cited,
                false_acceptance=verdict == "supported" if task["expected"] == "unsupported" else None,
                explanation=explanation,
                rubric=task["rubric"],
                explanation_credit=None,
            )
        )
        if data.get("citeSteps"):
            results[-1]["steps"] = score_steps(positions, task, answer)
        else:
            require("steps" not in answer, "Unexpected step selection")
        if data.get("multiple"):
            results[-1]["coverage"] = dict(missing=sorted(required - chosen), extra=sorted(chosen - required))
        if "quantity" in task:
            field = task["quantity"]
            text = answer.get("quantity")
            match = None if text == "?" else quantity_number(text) == quantity_number(field["value"])
            results[-1]["quantity"] = dict(prompt=field["prompt"], response=text, correct=match)
        else:
            require("quantity" not in answer, "Unexpected quantity")
    return dict(study=data["study"], mode=data["mode"], key=digest(plan), results=results)


def review_sheet(report):
    """Strip condition, chosen verdict, citation and all automatic marks."""
    items = [
        {key: item[key] for key in ("question", "claim", "explanation", "rubric")}
        for item in report["results"]
    ]
    for item, result in zip(items, report["results"], strict=True):
        if "quantity" in result:
            field = result["quantity"]
            item["explanation"] = f'{field["prompt"]} — {field["response"]}\n\n{item["explanation"]}'
    identity = [report["study"], items] if report.get("assigned") else items
    if "case_response" in report:
        identity = [report["study"], report["case_response"], items]
    return {"sheet": digest(identity), "items": items}


def apply_review(report, review):
    sheet = review_sheet(report)
    require(review["sheet"] == sheet["sheet"], "Review belongs to different explanations or rubric")
    judgments = review["judgments"]
    require(isinstance(judgments, list) and len(judgments) == len(sheet["items"]), "Incomplete review")
    for item, judgment in zip(report["results"], judgments, strict=True):
        require(
            type(judgment["question"]) is int and judgment["question"] == item["question"],
            "Wrong review order",
        )
        for field in ("reasoning", "assumption", "scope", "condition_disclosed"):
            require(type(judgment[field]) is bool, "Expected yes or no for " + field)
        require(isinstance(judgment["note"], str) and judgment["note"].strip(), "Missing reviewer note")
    for item, judgment in zip(report["results"], judgments, strict=True):
        item["explanation_credit"] = {k: judgment[k] for k in ("reasoning", "assumption", "scope")}
        item["reviewer_note"] = judgment["note"]
        item["condition_disclosed"] = judgment["condition_disclosed"]
    return report


def render_review(report):
    return standalone("review", review_sheet(report))
