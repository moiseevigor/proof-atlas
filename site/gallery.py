"""Generate crawlable public notes and reader editions from a curated local list."""
from html import escape
from pathlib import Path
import gzip
import json
from collatz import PASSAGES
from public_reader import add_navigation, publish_studies
from proof_atlas import project, starter
from proof_atlas.lean import axiom_commands

BASE = "https://proofatlas.dev/"
BISTRO = "https://bistroresearch.com"
ROOT = Path(__file__).parent
COLLABORATE = f"""<section class="bistro" aria-label="Bistro Research">
<div><small>Distributed research · Bistro Research</small>
<h2>Research together on Bistro.</h2>
<p>Pick up where a proof ends. Split an open question into tasks, invite collaborators and their AI agents, and compare independent results.</p>
<div class="bistroLinks"><a href="{BISTRO}/contribute#projects">Start a project ↗</a>
<a href="{BISTRO}/projects">Find a team ↗</a>
<a href="{BISTRO}/p/proof-atlas">Proof Atlas on Bistro ↗</a></div></div>
<svg viewBox="0 0 310 160" aria-hidden="true">
<g stroke="#77a6eb" fill="none" stroke-width="2">
<path d="M37 78H55C99 78 79 24 122 24H181C218 24 203 78 248 78H270M55 78H248M55 78C99 78 79 132 122 132H181C218 132 203 78 248 78"/>
</g><g fill="#89dcf9"><circle cx="37" cy="78" r="7"/><circle cx="148" cy="24" r="6"/>
<circle cx="148" cy="78" r="6"/><circle cx="148" cy="132" r="6"/></g>
<circle cx="270" cy="78" r="14" fill="#ffda91"/><path d="M263 78l5 5 9-10" fill="none" stroke="#101e3c" stroke-width="2.5"/></svg></section>"""

NEXT_TASK = {
    "collatz": "Can you reproduce the Collatz step-count records below a billion?",
    "sums-of-three-cubes": "Can you independently check the known three-cube solutions?",
    "twin-primes": "How closely does the twin-prime count up to 10¹⁰ match the prediction?",
}

PROBLEMS = [
    dict(slug="collatz", module="Collatz", name="The Collatz conjecture",
         label="An infinite family", title="Why powers of two reach one",
         question="Start with a positive integer. Halve it if it is even. Otherwise multiply it by three and add one. Must the sequence reach one?",
         text="For every natural number k, starting at 2ᵏ leads to 1 after k applications of the Collatz rule.",
         proof="Start with 2⁰ = 1. No steps are needed. For the induction step, write 2ᵏ⁺¹ as 2 × 2ᵏ. It is even, so the first step leaves 2ᵏ. The induction hypothesis supplies the remaining k steps.",
         example="For 32 the five steps are 32 → 16 → 8 → 4 → 2 → 1.",
         scope="Lean proves the value after k steps. It makes no claim about the first hitting time or about convergence from arbitrary positive integers.",
         challenge="Can this argument start at 12?", answer="Halving gives 6 and then 3. The next step uses the odd rule, outside the induction on powers of two.",
         reference="https://arxiv.org/abs/1909.03562", author="Tao on almost all Collatz orbits"),
    dict(slug="sums-of-three-cubes", module="Cubes", name="42 as three cubes",
         label="A verified example", title="Three integers whose cubes sum to 42",
         question="Can three integer cubes sum to 42 if negative numbers are allowed?",
         text="The cubes of −80538738812075974, 80435758145817515 and 12602123297335631 sum to 42.",
         proof="Cube each signed integer before adding. The two positive cubes exceed the magnitude of the negative cube by exactly 42. Lean reduces both sides of the equality to the same integer, so reflexivity closes the proof.",
         example="The values come from Andrew Booker and Andrew Sutherland’s search. Try replacing the negative sign with a positive one to see why cancellation matters.",
         scope="Lean checks this witness using exact integers. The proof gives neither a search algorithm nor a classification of all solutions.",
         challenge="Why avoid floating point here?", answer="The cubes have over 50 digits. Ordinary double precision loses the small difference between quantities of this size.",
         reference="https://arxiv.org/abs/2007.01209", author="Booker and Sutherland on sums of three cubes"),
    dict(slug="twin-primes", module="Twins", name="Twin primes",
         label="A necessary condition", title="Why the middle number is a multiple of six",
         question="Twin primes differ by two. Which positions could contain a pair of twin primes greater than three?",
         text="If p is odd and neither p nor p + 2 is divisible by three, the middle number p + 1 is divisible by six.",
         proof="An odd number has an even successor. Of three consecutive integers, exactly one is divisible by three. Both endpoints are excluded, so the middle is divisible by two and three. Equivalently, of the six possible remainders for p, only the remainder 5 survives.",
         example="The primes 11 and 13 surround 12. The pair 23 and 25 also surrounds a multiple of six, but 25 is composite.",
         scope="Lean checks the residue argument under explicit hypotheses. Primes above three meet these hypotheses. The test alone cannot establish primality or infinitely many twin primes.",
         challenge="Why exclude the pair 3 and 5?", answer="Its left endpoint is divisible by three. The middle number 4 is even but is not divisible by six.",
         reference="https://mathworld.wolfram.com/TwinPrimes.html", author="MathWorld on twin primes"),
]


def page(site, path, title, description, body):
    folder = site / path
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "index.html").write_text(f"""<!doctype html>
<html lang="en"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{escape(title)} · Proof Atlas</title>
<meta name="description" content="{escape(description)}">
<link rel="canonical" href="{BASE}{path}/">
<link rel="stylesheet" href="/page.css"></head>
<body class="atlas_page atlas_landing"><!-- site header -->
<main class="collection">{body}</main>
<!-- site footer -->
</body></html>""")


def graphic(module):
    if module == "Collatz":
        marks = '<path d="M22 22H72V55H122V75H172V88H222V95H272V99" fill="none" stroke="currentColor" stroke-width="2"/>'
        for i, y in enumerate([22,55,75,88,95,99]):
            x = 22 + 50*i
            marks += f'<circle cx="{x}" cy="{y}" r="5"/><text x="{x}" y="{y+22}">{32 >> i}</text>'
    elif module == "Cubes":
        marks = '<text x="220" y="92" font-size="75" font-family="Georgia">42</text>'
        for x,y in [(55,37),(110,37),(83,80)]:
            marks += f'<g transform="translate({x} {y})" stroke="currentColor"><path d="M-23 0L0 -13L23 0V26L0 39L-23 26Z" fill="none"/><path d="M-23 0L0 13V39L-23 26Z" opacity=".32"/><path d="M0 13L23 0" fill="none"/></g>'
    else:
        marks = '<path d="M17 69H283M106 48V32H194V48" fill="none" stroke="currentColor"/>'
        for n in range(9,16):
            x = 150 + 44*(n-12)
            r = 9 if n in [11,13] else 4
            marks += f'<circle cx="{x}" cy="69" r="{r}"/><text x="{x}" y="98">{n}</text>'
    return f'<svg viewBox="0 0 300 140" aria-hidden="true" fill="currentColor" text-anchor="middle">{marks}</svg>'


FOLLOW_UPS = {
    "Collatz": ("OddTurn", "Where halving stops",
                "Starting at 12, the second value after the start is 3 and the third is 10.",
                "The first two steps divide 12 and 6 by two. At 3 the odd rule takes over, giving 3 × 3 + 1 = 10.",
                "Lean evaluates two finite walks using the same step function as the first proof.",
                "A change of direction neither proves nor disproves eventual convergence."),
    "Cubes": ("Perturbation", "What changes if the last base increases by one?",
              "The sum increases by 476440534803748467899480278511377.",
              "The first two cubes cancel when we subtract the original sum. For the last base z, expand (z + 1)³ − z³ to get 3z² + 3z + 1.",
              "Lean computes the difference of the two integer cubes at this particular z.",
              "The calculation does not address other triples with the same sum."),
    "Twins": ("FalseConverse", "Does every multiple of six sit between primes?",
              "24 passes the divisibility test, yet its right neighbour 25 equals 5 × 5.",
              "The neighbours are 23 and 25. One composite endpoint is enough to rule out a twin prime pair.",
              "Lean checks the remainder of 24 and the factorization of 25.",
              "The residue test leaves candidates that still need primality checks."),
}

STUDIES = [
    ("admissions", "reversals", 2, "Simpson’s paradox", "Compare pooled and standardized admissions rates"),
    ("mendel", "mendel", 2, "Mendel’s peas", "Allocate ten disputed cases and watch the ratio change"),
    ("expansion", "expansion", 2, "Cosmic expansion", "Widen two intervals until they overlap"),
    ("example", None, 1, "Temperature bounds", "Find the error that could explain a simulated rise"),
]


def load_record(module):
    src = ROOT / "editions" / module
    record = json.loads(gzip.decompress(src.with_suffix(".json.gz").read_bytes()))
    theorem = record["packet"]["name"]
    if record["source"] != src.with_suffix(".lean").read_text() + axiom_commands([theorem]):
        raise ValueError(f"Recompile the changed Lean source for {module}")
    if set(record["axioms"]) - {"propext", "Quot.sound", "Classical.choice"}:
        raise ValueError(f"Review axioms for {module}")
    return record


def edition(site, work, item):
    module = item["module"]
    record = load_record(module)
    other, title, text, proof, scope, limit = FOLLOW_UPS[module]
    follow = load_record(other)
    slug = item["slug"]
    path = "gallery/" + slug
    statement = {k:item[k] for k in ("title", "text", "proof", "scope", "challenge", "answer")}
    statement.update(id="result", number="1", kind="inference")
    second = dict(id="comparison", number="2", kind="inference", title=title, text=text,
                  proof=proof, scope=scope, limit=limit)
    paper = dict(name=item["name"], key=slug, file=module+".tex", question=item["question"],
                 lead=item["example"], start=0, groups=[[0, item["label"], item["example"]],
                 [1, "Test the boundary", title]], statements=[statement, second])
    folder = work / slug
    formal = {"result": record, "comparison": follow}
    extra = ""
    if slug == "collatz":
        paper["groups"] = [[0, "Follow the orbit", title], [2, "Join walks", "A checkpoint"],
                           [5, "Work backwards", "An odd family"]]
        for number, passage in enumerate(PASSAGES, 3):
            key = passage["id"]
            paper["statements"].append(dict(passage, number=str(number)))
            formal[key] = load_record(key)
        extra = '<h2>From one orbit to an infinite family</h2><ol start="3">' + "".join(
            f'<li><a href="reader/#book=0&amp;claim={i}">{entry["title"]}</a></li>'
            for i, entry in enumerate(PASSAGES, 2)) + "</ol>"
    sources = " · ".join(f'<a href="reader/lean/{r["module"]}.lean">{r["packet"]["name"]}</a>'
                         for r in formal.values())
    starter.build(paper, folder, formal=formal)
    detail = f"""<article class="note">
<a class="back" href="/gallery/">← Proof gallery</a>
<div class="problemIntro"><div>
<small>{item['name']} · {item['label']}</small><h1>{item['title']}</h1>
<p>{item['question']}</p>
<div class="actions"><a class="readArticle primary" href="reader/">Read the article →</a>
<a class="read" href="reader/#book=0&amp;claim=0&amp;mode=geometry&amp;view=tree&amp;id=0&amp;route={record['path']}">Explore the proof →</a></div>
</div><figure>{graphic(module)}<figcaption>Verified result</figcaption><p>{item['text']}</p></figure></div>
<div class="problemBody"><div class="argument"><h2>Argument</h2><p>{item['proof']}</p><p>{item['example']}</p>
<h2>{title}</h2><p>{text}</p><p>{proof}</p>
<p><a class="comparison" href="reader/#book=0&amp;claim=1&amp;mode=geometry&amp;view=tree&amp;id=1&amp;route={follow['path']}">Inspect the second proof →</a></p>
<details><summary>{item['challenge']}</summary><p>{item['answer']}</p></details>
{extra}</div>
<aside><h2>What Lean checks</h2><p>{item['scope']}</p>
<h3>Source files</h3><p>Lean {record['version']} · {sources} · <a href="{slug}.zip" download>Download edition</a></p>
<p><a href="{item['reference']}">{item['author']} ↗</a></p></aside></div>
<section class="bistro nextTask"><div><small>Bistro Research · Next question</small>
<h2>{NEXT_TASK[slug]}</h2>
<p>Start with a suggested task. Invite collaborators to run independent checks and compare results.</p>
<div class="bistroLinks"><a href="{BISTRO}/contribute?start={slug}&amp;task=0#projects">Start a project ↗</a>
<a href="{BISTRO}/gallery/{slug}">Explore the problem ↗</a></div></div></section></article>"""
    page(site, path, item["name"]+" in Lean · "+item["title"], item["text"], detail)
    project.build(folder, site / path / "reader")
    add_navigation(site, path + "/reader")
    project.pack(folder, site / path / (slug+".zip"))
    return f"""<a class="entry" href="/gallery/{slug}/">{graphic(module)}
<small>{item['label']}</small><h2>{item['name']}</h2><p>{item['title']} →</p></a>"""


def gallery(site, work):
    entries = "".join(edition(site, work, item) for item in PROBLEMS)
    publish_studies(site, work, STUDIES)
    rows = "".join(f'<a class="study" href="/{slug}/">{title} <span>{description} →</span></a>'
                   for slug, _, claim, title, description in STUDIES)
    shelf = f'<div class="shelf">{entries}</div><h2>Evidence in science</h2>{rows}'
    home = site / "index.html"
    preview = f"""{COLLABORATE}
<section class="collection preview" aria-labelledby="galleryTitle">
<small>Public collection</small>
<div class="galleryHeading"><h2 id="galleryTitle">Proof gallery</h2><a href="/gallery/">Browse all seven atlases →</a></div>
{shelf}</section>"""
    home.write_text(home.read_text().replace("<!-- public gallery -->", preview))
    page(site, "gallery", "Proof gallery · Famous problems in Lean",
         "Explore Collatz, twin primes and sums of three cubes. Follow a short argument into a compiled Lean proof, then inspect its assumptions.",
         f"""<small>Public collection · Lean 4</small><h1>Proof gallery</h1>
<p class="intro">Pick a famous problem. Read one precise claim, follow its proof in Lean and see where the argument stops.</p>
{shelf}
<div class="research"><small>Full research articles</small><h2>Sub-Riemannian geometry</h2>
<p>Follow the proof of Theorem 4.1 from the article to the exact lines in Lean.</p>
<a class="primary" href="/se2/#book=0&amp;claim=4&amp;id=524&amp;fragment=proof-step-9&amp;geometry=wide">Explore the proof →</a>
<a href="/#articles">All SE(2) articles →</a></div>
{COLLABORATE}
<h2>Contribute an edition</h2>
<p class="intro">Find a question in the <a href="{BISTRO}/gallery">Bistro Research problem gallery</a>.
<a href="https://github.com/moiseevigor/proof-atlas/issues/new">Suggest a public atlas</a> with a source, a precise claim, a reproducible Lean file and permission to publish. Each entry is reviewed before inclusion.</p>""")
    urls = [BASE, BASE+"demo/", BASE+"gallery/"] + [BASE+"gallery/"+r["slug"]+"/" for r in PROBLEMS]
    (site / "sitemap.xml").write_text('<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        + "".join(f"<url><loc>{url}</loc></url>\n" for url in urls) + "</urlset>\n")
    (site / "robots.txt").write_text(f"User-agent: *\nAllow: /\nSitemap: {BASE}sitemap.xml\n")
