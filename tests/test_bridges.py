import copy
import unittest

from proof_atlas.bridges import source, validate_bridge
from proof_atlas.replay import canonical, sha


class BridgeTests(unittest.TestCase):
    def setUp(self):
        plan = dict(
            article="notes",
            statement="comparison",
            question="Which?",
            limit="Inputs alone",
            inputs=[],
            results=[dict(name="Example.rule", text="A implies B")],
        )
        self.entries, self.terms = [], []
        self.report = dict(mode="objects", classifier_sha256="c", lean="Lean", results=[])
        for name in ["A", "B"]:
            domain = dict(name="h", route="type/body/domain", instance=False, proposition=True, display=name)
            self.report["results"].append(dict(inputs=[domain], object="obj"))
            self.terms.append(dict(module="Library", name="Library." + name, hash="obj"))
            ref = dict(declaration="Library." + name, route=domain["route"])
            self.entries.append(dict(article="notes", statement="comparison", domain=name, **ref))
            plan["inputs"].append(dict(alias=name, **ref))
        body = "-- test only"
        script, modules = source(plan, body, self.entries, self.terms, self.report)
        self.assertIn("atlasDomain% Library Library.B 1 h", script)
        self.assertEqual(modules, {"Library": "obj"})
        digest = sha(script.encode())
        results = [dict(aliases=["A", "B"], axioms=[], type="A → B", name="Example.rule")]
        self.bridge = dict(
            plan=plan,
            body=body,
            source=script,
            sha256=digest,
            results=results,
            digest=sha(canonical(["Lean", plan, digest, results])),
        )

    def check(self, bridge):
        validate_bridge(bridge, self.entries, self.terms, self.report)

    def test_record(self):
        self.check(self.bridge)
        for key in ["source", "body", "digest", "sha256"]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.check(dict(self.bridge, **{key: "changed"}))
        for key, value in [("aliases", ["A"]), ("axioms", ["sorryAx"]), ("name", "Other"), ("type", "B → A")]:
            altered = copy.deepcopy(self.bridge)
            altered["results"][0][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.check(altered)

    def test_locations(self):
        for key, value in [("route", "type/fn/arg/domain"), ("alias", "B"), ("declaration", "Other")]:
            altered = copy.deepcopy(self.bridge)
            altered["plan"]["inputs"][0][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.check(altered)
        self.report["results"][0]["inputs"][0]["instance"] = True
        with self.assertRaises(ValueError):
            self.check(self.bridge)
