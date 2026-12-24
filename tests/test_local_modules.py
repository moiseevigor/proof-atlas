"""Cross-module proof chains, source pins and trace insertion."""

from pathlib import Path
import tempfile
import unittest

from proof_atlas import citations, project, starter
from proof_atlas.local_modules import dependencies, visible
from proof_atlas.tracing import instrument


class LocalModulesTest(unittest.TestCase):
    def test_graph(self):
        graph = dependencies(
            dict(B="import A\nimport Width\n", A="import Std\n", C="import B\n", D=""),
            dict(Width="import A\n"),
        )
        self.assertLess(list(graph).index("A"), list(graph).index("Width"))
        self.assertLess(list(graph).index("Width"), list(graph).index("B"))
        self.assertEqual(graph["C"], {"A", "B", "C", "Width"})
        terms = [dict(module=name, name=name.lower()) for name in "ABCD"]
        self.assertEqual(visible(terms, graph["C"]), {"a": 0, "b": 1, "c": 2})

    def test_invalid_graph(self):
        for sources, support in [
            (dict(A="import B"), {}),
            (dict(A="import B", B="import A"), {}),
            (dict(A="import Lake.MyModule"), {}),
            (dict(A="import Std\nimport X Y"), {}),
            (dict(A=""), dict(A="")),
            (dict(A=""), dict(Extra="")),
            (dict(A="import Init", Init=""), {}),
            (dict(A="", a=""), {}),
        ]:
            with self.subTest(sources=sources), self.assertRaises(ValueError):
                dependencies(sources, support)

    def test_header(self):
        prefix = "-- a comment\nimport A -- first\n\nimport B\n"
        marked = instrument(prefix + "theorem test : True := by trivial", ["True"])
        self.assertTrue(marked.startswith(prefix + "abbrev atlasMark0"))
        self.assertIn("theorem test : (atlasMark0 (True))", marked)

    def test_article(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "data"
            starter.init(root, example="weighing-modules")
            single = Path(tmp) / "single"
            starter.init(single, example="weighing")
            audit = citations.audit(root, arguments=True)
            self.assertEqual(audit["unlisted"], [])
            self.assertEqual(audit["counts"], dict(direct=4, indirect=1))
            self.assertEqual(audit["citations"], citations.audit(single)["citations"])
            self.assertEqual(sum(len(x["rows"]) for x in audit["calls"]), 46)
            modules = audit["source_modules"]
            self.assertEqual(modules["Balance"]["imports"], ["Loss", "Width"])
            self.assertEqual(modules["Width"]["indexed"], [])
            self.assertTrue(modules["Width"]["support"])
            file = root / "lean/Width.lean"
            file.write_text(file.read_text() + "-- changed\n")
            with self.assertRaisesRegex(ValueError, "Changed Lean support"):
                project.validate(root)
