"""Navigation for the hosted editions only. Leave standalone exports portable."""
from pathlib import Path
from html import escape
import shutil
import json
from proof_atlas import project, starter

ROOT = Path(__file__).parent


def add_navigation(site, path, study=None, claim=None):
    reader = site / path / "index.html"
    html = reader.read_text()
    start = html.index("<header><strong>") + len("<header>")
    end = html.index("</strong>", start) + len("</strong>")
    links = '<a class="atlas_return" href="/gallery/">← Gallery</a>'
    if not study:
        links += '<a class="atlas_note" href="../">Problem</a>'
    assets = ""
    if path == "gallery/collatz/reader":
        shutil.copyfile(ROOT / "collatz.js", site / "collatz.js")
        atlas = json.loads((reader.parent / "atlas.json").read_text())
        routes = escape(json.dumps([dict(path=t["path"], dep=t["dep"]) for t in atlas]))
        assets += f'<script type="module" src="/collatz.js" data-orbit="{routes}"></script>'
    if study:
        book = json.loads((reader.parent / "books.json").read_text())[0]
        term, = book["claims"][claim]["ids"]
        route = json.loads((reader.parent / "atlas.json").read_text())[term]["path"]
        link = f"#book=0&amp;claim={claim}&amp;mode=geometry&amp;view=tree&amp;id={term}&amp;route={route}"
        assets += f'<script type="module" src="/study.js" data-study="{study}" data-proof="{link}"></script>'
    hosted = html[:start] + links + html[end:].replace("</header>", "</header>" + assets, 1)
    reader.write_text(hosted.replace("<body ", '<link rel="stylesheet" href="/page.css"><body ', 1))


def publish_studies(site, work, studies):
    shutil.copyfile(ROOT / "study.js", site / "study.js")
    for slug, example, claim, _, _ in studies:
        folder = work / slug
        starter.init(folder, example=example)
        project.build(folder, site / slug)
        project.pack(folder, site / slug / "edition.zip")
        add_navigation(site, slug, slug, claim)
