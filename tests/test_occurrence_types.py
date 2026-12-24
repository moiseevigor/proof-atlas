"""Contract checks that do not invoke a Lean installation."""

from copy import deepcopy
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from proof_atlas import occurrence_types as types, starter


class OccurrenceTest(unittest.TestCase):
    def setUp(self):
        self.packet = dict(
            type=3,
            value=3,
            kind=[4, 0, 5, 7],
            children=[[], [], [0, 1], [0, 2]],
            payloads=[{}, dict(index=0), {}, dict(binderName="n")],
        )
        self.route = "type/body/arg"
        self.row = dict(
            route=self.route, expression="n", type="Nat", expected="Nat", scope=["type"], binder="type"
        )

    def test_owner(self):
        row = types.checked(self.packet, [self.route], [deepcopy(self.row)])[0]
        self.assertEqual(row["node"], 1)
        for override in [
            dict(route="value/body/arg"),
            dict(scope=["value"]),
            dict(binder="value"),
            dict(expected=""),
            dict(type=None),
        ]:
            with self.assertRaises(ValueError):
                types.checked(self.packet, [self.route], [self.row | override])
        missing = deepcopy(self.row)
        del missing["expected"]
        with self.assertRaisesRegex(ValueError, "argument check"):
            types.checked(self.packet, [self.route], [missing])

    def test_eligibility(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "paper"
            starter.init(root)
            with patch.object(types, "run") as run:
                for kwargs in [
                    {},
                    dict(compile_sources=True, objects=[root]),
                    dict(compile_sources=True, import_paths=[root]),
                ]:
                    with self.assertRaises(ValueError):
                        types.infer(root, 0, ["type"], **kwargs)
                for paths in [[], ["type", "type"], ["type/bad"], ["type\nvalue"]]:
                    with self.assertRaises(ValueError):
                        types.infer(root, 0, paths, compile_sources=True)
                run.assert_not_called()

    def test_import(self):
        with self.assertRaises(ValueError):
            types.script("Wrong\nimport Other")
        code = types.script("My.Theorem")
        self.assertTrue(code.startswith("import «My».«Theorem»"))
        self.assertIn("Kernel.check", code)
        self.assertIn("Kernel.isDefEq", code)
        self.assertNotIn("def main : IO", code)
