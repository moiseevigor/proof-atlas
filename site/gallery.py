"""Generate crawlable public notes and reader editions from a curated local list."""
from html import escape
from pathlib import Path
import gzip
import json
from proof_atlas import project, starter
from proof_atlas.lean import axiom_commands

BASE = "https://proofatlas.dev/"
BISTRO = "https://bistroresearch.com"
ROOT = Path(__file__).parent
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
    header = (ROOT / "index.html").read_text().split("<header>")[1].split("<nav>")[0]
    header = header.replace('href="./"', 'href="/"')
    (folder / "index.html").write_text(f"""<!doctype html>
<html lang="en"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{escape(title)} · Proof Atlas</title>
<meta name="description" content="{escape(description)}">
<link rel="canonical" href="{BASE}{path}/">
<link rel="stylesheet" href="/page.css"></head>
<body class="atlas_page"><header>{header}<nav><a href="/gallery/">Gallery</a><a href="/demo/">Demo</a><a href="/#install">Install</a></nav></header>
<main class="collection">{body}</main>
<footer><a href="{BISTRO}/p/proof-atlas">Proof Atlas at Bistro Research ↗</a>
<a href="https://github.com/moiseevigor/proof-atlas">Source on GitHub ↗</a></footer>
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


def edition(site, work, item):
    module = item["module"]
    src = ROOT / "editions" / module
    record = json.loads(gzip.decompress(src.with_suffix(".json.gz").read_bytes()))
    theorem = record["packet"]["name"]
    if record["source"] != src.with_suffix(".lean").read_text() + axiom_commands([theorem]):
        raise ValueError(f"Recompile the changed Lean source for {module}")
    if set(record["axioms"]) - {"propext", "Quot.sound", "Classical.choice"}:
        raise ValueError(f"Review axioms for {module}")
    slug = item["slug"]
    path = "gallery/" + slug
    statement = {k:item[k] for k in ("title", "text", "proof", "scope", "challenge", "answer")}
    statement.update(id="result", number="1", kind="inference", limit=item["scope"])
    paper = dict(name=item["name"], key=slug, file=module+".tex", question=item["question"],
                 lead=item["example"], groups=[[0, item["label"], item["scope"]]], statements=[statement])
    folder = work / slug
    starter.build(paper, folder, formal={"result":record})
    detail = f"""<article class="note"><a href="/gallery/">← All atlases</a>
<small>{item['name']} · {item['label']}</small><h1>{item['title']}</h1>
<p>{item['question']}</p><p><strong>{item['text']}</strong></p>
<h2>Argument</h2><p>{item['proof']}</p><p>{item['example']}</p>
<aside><strong>What Lean checks</strong><p>{item['scope']}</p>
<a class="read" href="reader/#book=0&amp;claim=0&amp;mode=geometry&amp;view=tree&amp;id=0&amp;route={record['path']}">Explore the proof →</a></aside>
<details><summary>{item['challenge']}</summary><p>{item['answer']}</p></details>
<p>Lean {record['version']} · <a href="reader/lean/{module}.lean">{theorem}</a> · <a href="{slug}.zip" download>Download edition</a></p>
<p><a href="{item['reference']}">{item['author']} ↗</a><br>
<a href="{BISTRO}/gallery/{slug}">Explore the wider problem at Bistro Research ↗</a></p></article>"""
    page(site, path, item["name"]+" in Lean · "+item["title"], item["text"], detail)
    project.build(folder, site / path / "reader")
    project.pack(folder, site / path / (slug+".zip"))
    return f"""<a class="entry" href="{slug}/">{graphic(module)}
<small>{item['label']}</small><h2>{item['name']}</h2><p>{item['title']} →</p></a>"""


def gallery(site, work):
    entries = "".join(edition(site, work, item) for item in PROBLEMS)
    for slug in ("mendel", "expansion"):
        starter.init(work / slug, example=slug)
        project.build(work / slug, site / slug)
    page(site, "gallery", "Proof gallery · Famous problems in Lean",
         "Explore Collatz, twin primes and sums of three cubes. Follow a short argument into a compiled Lean proof, then inspect its assumptions.",
         f"""<small>Public collection · Lean 4</small><h1>Proof gallery</h1>
<p class="intro">Pick a famous problem. Read one precise claim, follow its proof in Lean and see where the argument stops.</p>
<div class="shelf">{entries}</div>
<h2>Evidence in science</h2>
<a class="study" href="/admissions/">Simpson’s paradox <span>Berkeley admissions and the effect of weighting →</span></a>
<a class="study" href="/mendel/">Mendel’s peas <span>Seven ratios and a disputed count →</span></a>
<a class="study" href="/expansion/">Cosmic expansion <span>Two reported intervals and their separation →</span></a>
<a class="study" href="/example/">Temperature bounds <span>A simulated measurement with uncertain readings →</span></a>
<h2>Contribute an edition</h2>
<p class="intro">Find a question in the <a href="{BISTRO}/gallery">Bistro Research problem gallery</a>.
<a href="https://github.com/moiseevigor/proof-atlas/issues/new">Suggest a public atlas</a> with a source, a precise claim, a reproducible Lean file and permission to publish. Each entry is reviewed before inclusion.</p>""")
    urls = [BASE, BASE+"demo/", BASE+"gallery/"] + [BASE+"gallery/"+r["slug"]+"/" for r in PROBLEMS]
    (site / "sitemap.xml").write_text('<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        + "".join(f"<url><loc>{url}</loc></url>\n" for url in urls) + "</urlset>\n")
    (site / "robots.txt").write_text(f"User-agent: *\nAllow: /\nSitemap: {BASE}sitemap.xml\n")
