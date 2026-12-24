import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from proof_atlas.citations import audit
from proof_atlas.joint_paths import evidence
from proof_atlas.roles import library_roots


class JointChecks(unittest.TestCase):
    def setUp(self):
        self.nodes = [dict(name="caller"), dict(name="callee")]
        self.steps = [dict(origin=0, target=1, route="value/body/fn/fn")]
        self.decls = [dict(t, statement="True") for t in self.nodes]
        self.calls = [
            dict(
                result="True",
                arguments=[
                    dict(binder="p", instance=False, proposition=False, expected="Prop", actual="Prop"),
                    dict(binder="h", instance=False, proposition=True, expected="True", actual="True"),
                ],
            )
        ]

    def check(self):
        return evidence(self.nodes, self.steps, self.decls, self.calls)

    def test_order(self):
        rows = self.check()["calls"][0]["arguments"]
        self.assertEqual([x["path"] for x in rows], ["value/body/fn/arg", "value/body/arg"])

    def test_arity(self):
        self.calls[0]["arguments"].pop()
        with self.assertRaises(ValueError):
            self.check()

    def test_wrong_name(self):
        self.decls.reverse()
        with self.assertRaises(ValueError):
            self.check()

    def test_blank_type(self):
        self.calls[0]["arguments"][0]["expected"] = " "
        with self.assertRaises(ValueError):
            self.check()

    def test_options(self):
        for opts in [dict(check_joins=True), dict(import_paths=["lib"])]:
            with self.assertRaises(ValueError):
                audit("unused", **opts)

    def test_dependency_overlay(self):
        with TemporaryDirectory() as tmp:
            work = Path(tmp)
            for root in ("indexed", "lib"):
                package = work / root / "Shared"
                package.mkdir(parents=True)
                (package / "A.olean").write_text(root)
            (work / "lib/Shared/B.olean").write_text("extra")
            library_roots(work, ["Shared.A"], [work / "lib"])
            self.assertEqual((work / "indexed/Shared/A.olean").read_text(), "indexed")
            self.assertEqual((work / "indexed/Shared/B.olean").read_text(), "extra")
