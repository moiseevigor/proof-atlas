import gzip
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from proof_atlas import project, replay, roles, starter


class InputRoleTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "paper"

    def test_scoped_definition(self):
        packet = dict(
            type=2,
            kind=[4, 7, 8],
            children=[[], [0, 0], [0, 0, 1]],
            payloads=[
                dict(name="True"),
                dict(binderName="h", binderInfo="default"),
                dict(declName="condition"),
            ],
        )
        definition = dict(name="condition", route="type/value", display="True")
        row = dict(
            name="h", route="type/body/domain", locals=[definition], proposition=True, display="condition"
        )
        self.assertEqual(roles.checked_roles(packet, [row], None, None)[0]["locals"], [definition])
        self.assertEqual(roles.checked_roles(packet, [], None, None, legacy=True), [])
        for bad in [
            [],
            [dict(row, locals=[])],
            [dict(row, locals=[dict(definition, route="type/type")])],
            [dict(row, locals=[dict(definition, name="another")])],
        ]:
            with self.assertRaises(ValueError):
                roles.checked_roles(packet, bad, None, None)

    def test_legacy_digest(self):
        starter.init(self.root, example="replay")
        from proof_atlas.study import read_plan

        obj, src = read_plan("replay")["reports"]
        manifest = project.validate(self.root)
        terms = json.loads((self.root / "atlas.json").read_bytes())
        packet = json.loads(gzip.decompress((self.root / "terms/0.gz").read_bytes()))
        for base in (obj, src):
            rows = base["results"]
            rows[0]["inputs"] = [
                dict(**d, display="sample", proposition=False, premises=[])
                for d in roles.domains(packet, legacy=True)
            ]
            report = replay.report_data(base["mode"], base["lean"], manifest, terms, rows, legacy=True)
            self.assertTrue(replay.check_metadata(terms, {"lean": "4.33.1"}, manifest, report))
            replay.checked_report(self.root, manifest, report)
            with self.assertRaisesRegex(ValueError, "metadata"):
                replay.checked_report(self.root, manifest, report | {"classifier_sha256": "0" * 64})

    def test_scoped_conditions(self):
        starter.init(self.root, example="drift")
        plan = replay.annotations(self.root)
        packet = json.loads(gzip.decompress((self.root / "terms/0.gz").read_bytes()))
        domains = list(roles.domains(packet))
        self.assertEqual(len(domains), 16)
        self.assertEqual([d["branch"] for d in domains], [""] * 7 + ["L"] * 9)
        rows = [d | dict(display="sample", proposition=i >= 11) for i, d in enumerate(domains)]
        checked = roles.checked_roles(packet, rows, plan, "rise")
        self.assertEqual(
            [x["premises"][0]["id"] for x in checked if x["premises"]],
            ["readings", "readings", "error", "error", "drift"],
        )
        self.assertEqual(sum(r["instance"] for r in checked), 6)
        for wrong in [rows[:-1], rows[::-1], rows + [rows[0]], [rows[0] | {"proposition": 1}] + rows[1:]]:
            with self.assertRaises(ValueError):
                roles.checked_roles(packet, wrong, plan, "rise")

    def test_existence_is_not_an_input(self):
        starter.init(self.root, example="expansion")
        for i, n in enumerate([11, 7, 7]):
            packet = json.loads(gzip.decompress((self.root / f"terms/{i}.gz").read_bytes()))
            self.assertEqual(len(list(roles.domains(packet))), n)

    def test_archive_binding(self):
        starter.init(self.root, example="replay")
        from proof_atlas.study import read_plan

        report = read_plan("replay")["reports"][1]
        manifest = project.validate(self.root, packets=True)
        packet = json.loads(gzip.decompress((self.root / "terms/0.gz").read_bytes()))
        row = report["results"][0]
        row["inputs"] = [
            dict(**d, display="sample", proposition=i >= 2, premises=[])
            for i, d in enumerate(roles.domains(packet))
        ]
        with self.assertRaisesRegex(ValueError, "metadata"):
            replay.checked_report(self.root, manifest, report)
        report["classifier_sha256"] = replay.sha(roles.CLASSIFIER.read_bytes())
        replay.checked_report(self.root, manifest, report)
        row["inputs"][2]["premises"] = [{"index": 0, "id": "readings", "title": "invented"}]
        with self.assertRaisesRegex(ValueError, "result"):
            replay.checked_report(self.root, manifest, report)

    def test_object_mode(self):
        with self.assertRaisesRegex(ValueError, "requires --objects"):
            replay.replay(self.root, compile_sources=True, import_paths=[self.root])

    def test_library_imports(self):
        code = roles.library_code({"Group.Other", "Group.One"})
        self.assertIn("import «Group».«One»", code)
        self.assertNotIn("ATLAS_MODULE", code)
        with self.assertRaises(ValueError):
            roles.library_code({"Group.Thing\nimport Lean"})

    def test_object_report(self):
        starter.init(self.root, example="replay")
        from proof_atlas.study import read_plan

        obj, src = read_plan("replay")["reports"]
        manifest = project.validate(self.root, packets=True)
        packet = json.loads(gzip.decompress((self.root / "terms/0.gz").read_bytes()))
        terms = json.loads((self.root / "atlas.json").read_bytes())
        row = obj["results"][0]
        row["inputs"] = [
            dict(**d, display="sample", proposition=i >= 2, premises=[])
            for i, d in enumerate(roles.domains(packet))
        ]
        report = replay.report_data("objects", obj["lean"], manifest, terms, [row])
        self.assertIn("Supporting imports", report["scope"])
        replay.checked_report(self.root, manifest, report)
        with self.assertRaisesRegex(ValueError, "metadata"):
            replay.checked_report(self.root, manifest, report | {"scope": src["scope"]})
        row["inputs"][1]["route"] = "type/domain"
        with self.assertRaisesRegex(ValueError, "binder"):
            replay.checked_report(self.root, manifest, report)

    def test_isolation(self):
        terms = [dict(module=m) for m in ("Lab.A", "Lab.B", "Lab.C")]
        rows = [dict(inputs=[], environment=g) for g in ("main", "isolated", "main")]
        report = replay.report_data("objects", "test", [], terms, rows)
        self.assertEqual(report["isolated_modules"], ["Lab.B"])
        self.assertIn("two separate", report["scope"])
        self.assertNotEqual(
            report["classifier_sha256"], replay.sha(roles.library_code({"Lab.A", "Lab.B", "Lab.C"}).encode())
        )
        with self.assertRaisesRegex(ValueError, "Invalid classification"):
            replay.report_data("objects", "test", [], terms, [rows[0]] * 3)
        starter.init(self.root, example="replay")
        for group in [["Temperature"], ["Other"]]:
            with self.assertRaisesRegex(ValueError, "proper subset"):
                replay.replay(self.root, objects=[self.root], classify_inputs=True, isolate_modules=group)
