import json
from pathlib import Path
import tempfile
import unittest
from proof_atlas.draft import draft


class DraftTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.file = self.root / "paper.md"
        self.file.write_bytes(b"Title\r\nHello </script><script>bad()</script>\r\n")
        self.module = self.root / "Paper.lean"
        self.module.write_text("theorem paper : True := True.intro\n")
        self.out = self.root / "editor.html"
        draft(self.file, self.out, lean_source=self.module)
        self.html = self.out.read_text()
        self.payload = json.loads(self.html.split('id="payload">')[1].split("</script>")[0])
        self.plan = self.root / "plan.json"

    def test_text(self):
        self.assertNotIn("<script>bad()", self.html)
        self.assertEqual(self.payload["source"], self.file.read_text())
        self.assertEqual(self.payload["modules"][0]["text"], self.module.read_text())
        with self.assertRaises(FileExistsError):
            draft(self.file, self.out)

    def test_pins(self):
        paper = self.payload["paper"]
        lean = self.payload["modules"][0]
        paper["statements"] = [
            dict(
                id="a",
                excerpt="Title",
                at=1,
                number="1",
                kind="method",
                title="Test",
                text="",
                rests_on=[],
                alignment=[],
                formal=dict(module="Paper", sha256=lean["sha256"], name="paper", dependency="True.intro"),
            )
        ]
        self.plan.write_text(json.dumps(paper))
        draft(self.file, self.root / "again.html", lean_source=self.module, resume=self.plan)
        self.module.write_text("-- Changed\n")
        with self.assertRaisesRegex(ValueError, "original"):
            draft(self.file, self.root / "fail.html", lean_source=self.module, resume=self.plan)
        self.file.write_text(self.file.read_text())
        with self.assertRaisesRegex(ValueError, "edition changed"):
            draft(self.file, self.root / "fail.html", resume=self.plan)
        self.assertFalse((self.root / "fail.html").exists())

    def test_unknown_fields(self):
        paper = self.payload["paper"]
        paper["statements"] = [dict(id="a", excerpt="Title", at=1, unknown_setting="other")]
        self.plan.write_text(json.dumps(paper))
        with self.assertRaisesRegex(ValueError, "Unsupported"):
            draft(self.file, self.root / "fail.html", resume=self.plan)

    def test_bad_source(self):
        self.module.write_bytes(b"\r\n")
        with self.assertRaisesRegex(ValueError, "Lean module"):
            draft(self.file, self.root / "fail.html", lean_source=self.module)

    def test_imports(self):
        from proof_atlas.draft import read_modules

        other = self.root / "Other.lean"
        other.write_text("import Paper\n")
        with self.assertRaisesRegex(ValueError, "missing local"):
            read_modules([other])
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            read_modules([other, other])
        self.module.write_text("import Other\n")
        with self.assertRaisesRegex(ValueError, "Cyclic"):
            read_modules([other, self.module])

    def test_recover_modules(self):
        import proof_atlas
        from proof_atlas.draft import redraft
        from proof_atlas import project_source

        folder = self.root / "work"
        with project_source(Path(proof_atlas.__file__).with_name("weighing-modules.zip")) as src:
            redraft(src, folder)
            with self.assertRaises(FileExistsError):
                redraft(src, folder)
        modules = list(folder.glob("*.lean"))
        self.assertEqual(len(modules), 6)
        for file in modules:
            self.assertNotIn("#print axioms", file.read_text())
        plan = folder / "plan.json"
        manuscript = folder / "weighing.md"
        draft(manuscript, folder / "copy.html", lean_source=modules, resume=plan)
        (folder / "Width.lean").write_text("-- changed\n")
        with self.assertRaisesRegex(ValueError, "support modules"):
            draft(manuscript, folder / "bad.html", lean_source=modules, resume=plan)
        self.assertFalse((folder / "bad.html").exists())

    def test_all_annotated_editions(self):
        import proof_atlas
        from proof_atlas.draft import redraft
        from proof_atlas import project_source

        checked = []
        for package in sorted(Path(proof_atlas.__file__).parent.glob("*.zip")):
            with self.subTest(package=package.name), project_source(package) as src:
                if not (src / "annotations.json").exists():
                    continue
                target = self.root / package.stem
                redraft(src, target)
                page = (target / "editor.html").read_text()
                payload = json.loads(page.split('id="payload">')[1].split("</script>")[0])
                expected = json.loads((src / "annotations.json").read_bytes())
                for s in expected["statements"]:
                    s.pop("end")
                    if "frequencies" in s:
                        name = s["frequencies"]["file"]
                        self.assertEqual((target / name).read_bytes(), (src / "datasets" / name).read_bytes())
                self.assertEqual(payload["paper"], expected)
                plan = json.loads((target / "plan.json").read_bytes())
                for item in plan["statements"]:
                    meta = payload["generated"].get(item["id"], {})
                    self.assertFalse(set(meta.get("keys", [])) & item.keys())
                checked.append(package.stem)
        self.assertTrue(
            {"allocations", "admissions-linked", "drift", "units", "echo", "weighing-modules", "reversals"} <= set(checked)
        )

    def test_resume_data_pins(self):
        import proof_atlas
        from proof_atlas.draft import redraft
        from proof_atlas import project_source

        folder = self.root / "writing"
        with project_source(Path(proof_atlas.__file__).with_name("admissions-linked.zip")) as src:
            redraft(src, folder)
        plan = folder / "plan.json"
        manuscript = folder / "admissions.md"
        data = json.loads(plan.read_bytes())
        data["statements"][2]["text"] = "Invented conclusion"
        altered = folder / "changed.json"
        altered.write_text(json.dumps(data))
        with self.assertRaisesRegex(ValueError, "Leave generated"):
            draft(manuscript, folder / "fail.html", resume=altered)
        (folder / "UCBAdmissions.csv").write_bytes(b"edited")
        with self.assertRaisesRegex(ValueError, "Changed frequency"):
            draft(manuscript, folder / "fail.html", resume=plan)
        self.assertFalse((folder / "fail.html").exists())
