"""Generate the public site and public reader editions."""
from pathlib import Path
from string import Template
from tempfile import TemporaryDirectory
import shutil
from gallery import gallery
from proof_map import proof_map
import proof_atlas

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
shutil.copytree("site/demo", site / "demo", dirs_exist_ok=True)
home = site / "index.html"
home.write_text(home.read_text().replace("<!-- compiled proof map -->", proof_map(site)))

# The paired editions ship with their own pinned reader and Lean evidence.
for edition in ("se2",):
    shutil.copytree(Path("site/articles") / edition, site / edition, dirs_exist_ok=True)
