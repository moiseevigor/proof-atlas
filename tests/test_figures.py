import json
import math
import shutil
import tempfile
import unittest
import zipfile
from pathlib import Path

from proof_atlas import figures
from proof_atlas.project import pack, validate

HERE = Path(__file__).parent
FORMULAS = json.loads((HERE / "fixtures/figure-formulas.json").read_text())
PLAN = HERE.parent / "examples/figures/figures.json"


class Figures(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        self.root = self.tmp / "arch"
        with zipfile.ZipFile(HERE.parent / "examples/figures/arch.zip") as z:
            z.extractall(self.root)

    def add(self, change=lambda d: None):
        doc = json.loads(PLAN.read_text())
        change(doc["figures"][0])
        plan = self.tmp / "plan.json"
        plan.write_text(json.dumps(doc))
        return figures.add(self.root, plan)

    def test_formulas_match_the_browser(self):
        for text, values, expected in FORMULAS["values"]:
            self.assertAlmostEqual(figures.parse(text, list(values))(values), expected, msg=text)
        for text, values in FORMULAS["undefined"]:
            self.assertFalse(math.isfinite(figures.parse(text, list(values))(values)), text)
        for text in [*FORMULAS["refused"], "(" * 60 + "1" + ")" * 60, "-" * 150 + "1", "1+" * 100 + "1"]:
            with self.assertRaises(ValueError, msg=text):
                figures.parse(text, ["h"])

    def test_add_check_and_pack(self):
        validate(self.root, packets=True)  # an edition without figures stays valid
        self.assertEqual(self.add(), 1)
        validate(self.root, packets=True)
        self.assertIn("<svg", (self.root / "figures/arch.svg").read_text())
        pack(self.root, self.tmp / "arch.zip")
        with zipfile.ZipFile(self.tmp / "arch.zip") as z:
            self.assertLessEqual({"figures.json", "figures/arch.svg"}, set(z.namelist()))

    def test_a_wrong_figure_is_refused_and_nothing_is_written(self):
        before = (self.root / "atlas.config.json").read_bytes()
        for change, why in (
            (lambda d: d["functions"].update(dy="31*h*x*(1-x)*(1-2*x)"), "not the derivative"),
            (lambda d: d["functions"].update(y="fetch(1)"), "unknown word"),
            (lambda d: d["functions"].update(k="1/x"), "no finite value"),
            (lambda d: d["params"]["h"].update(default=9), "default inside"),
            (lambda d: d["params"]["h"].update(max=float("inf")), "needs numbers"),
            (lambda d: d["integral"].update(steps=10**6), "even number"),
            (lambda d: d.update(script="x.js"), "unknown fields"),
            (lambda d: d.update(claim="other"), "must name a statement"),
            (lambda d: d.update(term="other"), "must name a Lean result"),
            (lambda d: d.update(fallback="../secret.svg"), "still picture"),
            (lambda d: d["steps"][0]["at"].update(x=2), "inside their ranges"),
        ):
            with self.assertRaisesRegex(ValueError, why):
                self.add(change)
            self.assertEqual((self.root / "atlas.config.json").read_bytes(), before)
            self.assertFalse((self.root / "figures.json").exists())

    def edit(self, change):
        """Change figures.json by hand and pin it again."""
        doc = json.loads((self.root / "figures.json").read_text())
        change(doc["figures"][0])
        raw = json.dumps(doc).encode()
        (self.root / "figures.json").write_bytes(raw)
        config = json.loads((self.root / "atlas.config.json").read_text())
        config["pins"]["figures"] = figures.hashlib.sha256(raw).hexdigest()
        (self.root / "atlas.config.json").write_text(json.dumps(config))

    def test_a_stale_figure_is_refused(self):
        self.add()
        shutil.copytree(self.root, self.tmp / "copy")
        for change, why in (
            (lambda d: d["term"].update(sha="0" * 64), "another compilation"),
            (lambda d: d.update(passage="0" * 64), "another text"),
            (lambda d: d["steps"][0].update(route="type/body/value"), "which is not in flatEnds"),
        ):
            shutil.rmtree(self.root)
            shutil.copytree(self.tmp / "copy", self.root)
            self.edit(change)
            with self.assertRaisesRegex(ValueError, why):
                validate(self.root, packets=True)
        shutil.rmtree(self.root)
        shutil.copytree(self.tmp / "copy", self.root)
        with (self.root / "figures.json").open("a") as f:
            f.write(" ")
        with self.assertRaisesRegex(ValueError, "pins.figures"):
            validate(self.root)

    def test_an_unknown_renderer_is_kept_for_its_still_picture(self):
        self.add()
        self.edit(lambda d: d.update(renderer="surface/1", mesh=[1, 2]))
        validate(self.root, packets=True)


if __name__ == "__main__":
    unittest.main()
