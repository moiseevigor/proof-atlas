"""Generate the public site and public reader editions."""
from pathlib import Path
from string import Template
from tempfile import TemporaryDirectory
import shutil
from gallery import gallery
import proof_atlas
from proof_atlas import project, starter

site = Path("build/pages")
site.mkdir(parents=True, exist_ok=True)
for name in ("index.html", "page.js", "suggest.py", "googlef0f317cd85e5ab7d.html"):
    shutil.copyfile(Path("site") / name, site / name)
editor = Path(proof_atlas.__file__).parent / "editor"
template = Template((editor / "index.html").read_text())
(site / "editor.txt").write_text(template.substitute(
    data="ATLAS_PAYLOAD", css=(editor / "editor.css").read_text(), js=(editor / "editor.js").read_text()
))
with TemporaryDirectory() as work:
    gallery(site, Path(work))
    paper = Path(work) / "paper"
    starter.init(paper)
    project.build(paper, site / "example")
    admissions = Path(work) / "admissions"
    starter.init(admissions, example="reversals")
    project.build(admissions, site / "admissions")
shutil.copytree("site/demo", site / "demo", dirs_exist_ok=True)
