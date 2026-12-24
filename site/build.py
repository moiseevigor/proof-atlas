"""Generate only the public landing page and the synthetic example."""
from pathlib import Path
from string import Template
from tempfile import TemporaryDirectory
import shutil
import proof_atlas
from proof_atlas import project, starter

site = Path("build/pages")
site.mkdir(parents=True, exist_ok=True)
for name in ("index.html", "page.js", "suggest.py"):
    shutil.copyfile(Path("site") / name, site / name)
editor = Path(proof_atlas.__file__).parent / "editor"
template = Template((editor / "index.html").read_text())
(site / "editor.txt").write_text(template.substitute(
    data="ATLAS_PAYLOAD", css=(editor / "editor.css").read_text(), js=(editor / "editor.js").read_text()
))
with TemporaryDirectory() as work:
    paper = Path(work) / "paper"
    starter.init(paper)
    project.build(paper, site / "example")
