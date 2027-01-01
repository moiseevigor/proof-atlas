import gzip
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
import zipfile

import proof_atlas as atlas
from proof_atlas import project, starter


class ModuleTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.data = self.root / "paper"
        starter.init(self.data)

    def test_host_api_and_reader_precedence(self):
        (self.data / "app.js").write_text("wrong")
        rows = project.validate(self.data)
        self.assertTrue(atlas.uses({"contract": "ProofAtlas/2"}))
        self.assertFalse(atlas.uses({"contract": "ProofAtlas/1"}))
        self.assertIsNone(atlas.read("../reader/LICENSE"))
        self.assertIsNone(atlas.read("atlas.json"))
        self.assertEqual(atlas.about()["version"], "8cda22433ca1")
        # Substitute the imported digests to check the remaining upstream assets.
        upstream = atlas.template()["files"] | {
            "reading-path.js": "938900f6ff46ab3a04a02650cf6828a4c139d89361d497d1ec3723e572e65788",
            "paper.js": "d4be15aac42777b61a6ec913a269b622825d1fa0c07b3d8b9dc2e1803a73b078",
            "graph.js": "5d6c533e79159bd3d0b253c598bfafd714ab4927adf2b9253fd85fc2b1064152",
            "manuscript-reviews.js": "6fd03946a1d8c8f93097b5f3294ba67521346b7f3b6e21aa51e4fdbe4e2ab416",
            "call-inputs.js": "e55a8dd7dc73d757e43cb26f0a5dd5735c5aeee1251171a23b11a7a046c11aad",
            "style.css": "daa031490b9af4e97396f46f83ef67273626e769235bd340ca670e4592d6ac1b",
            "coverage.js": "de8b52be0fd21c6521a7285bac6bf6aa5c88a834c974feabbbb2b0b0ea02704c",
            "app.js": "e6d32d3eb761b4c721ee5227e90faa537f5641f778b6f5628482f759a7098db8",
            "inputs.js": "5707df4c6d991143027efcf60866cfe9c02279d259d67b22a1e14bea0db15a28",
            "locate.js": "d49c7e17a2f84a815e56516473ecb32de7c90f294d0b87519375769b4ea9b6a3",
            "editions.js": "2dd1bcb05ed1a653a4ef9d79aa951305556165cb11af3aa999bdc17762a40a30",
            "finder.js": "cf493c012dc964f1ea7e3183ac6a70fa0ce8b047fab2cf3994d03a3e3174cca0",
            "index.html": "df6aa34b478276534e82c29e4a199c0fcbfb235d15c5eea074f5aece9198de79",
        }
        upstream.pop("article-evidence.js")
        upstream.pop("premise-reviews.js")
        upstream.pop("possible-change.js")
        upstream.pop("subsets.js")
        upstream.pop("detections.js")
        upstream.pop("rounding.js")
        upstream.pop("citation-links.js")
        upstream.pop("record-links.js")
        upstream.pop("rate-trace.js")
        upstream.pop("reversal.js")
        upstream.pop("recursors.js")
        upstream.pop("proof-flow.js")
        upstream.pop("standard-arithmetic.js")
        upstream.pop("correspondence.js")
        upstream.pop("bindings.js")
        upstream.pop("judgments.js")
        upstream.pop("start.js")
        upstream.pop("continuous.js")
        upstream.pop("full-article.js")
        upstream.pop("illustrations.js")
        upstream.pop("argument-map.js")
        upstream.pop("alignment.js")
        upstream.pop("inferences.js")
        upstream.pop("figure.js")
        self.assertEqual(
            hashlib.sha256(json.dumps(upstream, sort_keys=True).encode()).hexdigest()[:12], "ca11668b129e"
        )
        self.assertIn("start.js", atlas.template()["files"])
        self.assertEqual(len(atlas.template()["files"]), 116)
        bodies = {key: (self.data / key).read_bytes() for key in atlas.INDEX}
        atlas.check(rows, bodies.__getitem__)
        bodies["books.json"] += b" "
        with self.assertRaisesRegex(ValueError, "digest"):
            atlas.check(rows, bodies.__getitem__)
        site = self.root / "site"
        project.build(self.data, site)
        self.assertEqual((site / "app.js").read_bytes(), atlas.read("app.js"))
        self.assertEqual((site / "books.json").read_bytes(), bodies["books.json"][:-1])
        with self.assertRaises(FileExistsError):
            project.build(self.data, site)

    def test_reproducible_archive(self):
        site = self.root / "site"
        project.build(self.data, site)
        a, b = self.root / "a.zip", self.root / "b.zip"
        project.pack(self.data, a)
        project.pack(site, b)
        self.assertEqual(a.read_bytes(), b.read_bytes())
        with zipfile.ZipFile(a) as z:
            self.assertFalse(atlas.FILES.intersection(z.namelist()))
            self.assertIn("terms/0.gz", z.namelist())
        with self.assertRaises(FileExistsError):
            project.pack(self.data, a)

    def test_changed_article(self):
        (self.data / "read/0-1.html").write_text("wrong edition")
        with self.assertRaisesRegex(ValueError, "html"):
            project.validate(self.data)

    def test_wrong_route(self):
        path = self.data / "atlas.json"
        terms = json.loads(path.read_text())
        terms[0]["links"]["type"] = {"0": "/domain"}
        path.write_text(json.dumps(terms))
        with self.assertRaisesRegex(ValueError, "route"):
            project.validate(self.data, packets=True)

    def test_changed_packet(self):
        (self.data / "terms/0.gz").write_bytes(gzip.compress(b"{}"))
        with self.assertRaisesRegex(ValueError, "digest"):
            project.validate(self.data, packets=True)

    def test_text_only(self):
        paper = json.loads(Path(starter.__file__).with_name("temperature.json").read_text())
        paper["statements"][0]["text"] = "<sample>"
        out = self.root / "custom"
        starter.build(paper, out)
        self.assertIn("&lt;sample&gt;", (out / "read/0-0.html").read_text())
        self.assertEqual(json.loads((out / "atlas.json").read_text()), [])
        self.assertNotIn("maps to Lean", (out / "read/0-1.html").read_text())
        paper["file"] = "../outside.tex"
        with self.assertRaises(ValueError):
            starter.build(paper, self.root / "escape")

    def test_symlink(self):
        (self.data / "outside").symlink_to(self.root)
        with self.assertRaisesRegex(ValueError, "Symlink"):
            project.validate(self.data)

    def test_expression_ports(self):
        import ast
        from proof_atlas.lean import occurrence

        ports = atlas.read("term.js").decode().split("export const ports=")[1].splitlines()[0]
        self.assertEqual(list(map(tuple, ast.literal_eval(ports))), project.PORTS)
        packet = json.loads(gzip.decompress((self.data / "terms/0.gz").read_bytes()))
        route = occurrence(packet, "Int.lt_of_lt_of_le")
        self.assertEqual(project.constant_at(packet, route), "Int.lt_of_lt_of_le")
        with self.assertRaises(ValueError):
            occurrence(packet, "absent")

    def test_published_counts(self):
        out = self.root / "counts"
        starter.init(out, example="mendel")
        project.validate(out, packets=True)
        claims = json.loads((out / "books.json").read_text())[0]["claims"]
        self.assertEqual([x["ids"] for x in claims], [[], [0], [1]])
        first = (out / "read/0-0.html").read_text()
        self.assertIn("<td>651</td><td>207</td><td>868</td>", first)
        self.assertIn("pdf#page=4", first)
        self.assertIn('data-pick="0,1"', (out / "read/0-2.html").read_text())
        self.assertEqual(
            [t["name"] for t in json.loads((out / "atlas.json").read_text())],
            ["printedCounts", "sensitivity"],
        )

    def test_evidence_validation(self):
        source = json.loads(Path(starter.__file__).with_name("mendel.json").read_text())["source"]
        statement = {"locator": "<source>", "page": 1}
        self.assertIn("&lt;source&gt;", starter.source_link(source, statement))
        for bad in ({"url": "javascript:alert(1)"}, {"sha256": "abc"}):
            with self.assertRaises(ValueError):
                starter.source_link(source | bad, statement)
        with self.assertRaises(ValueError):
            starter.render_table({"caption": "x", "columns": ["a", "b"], "rows": [[1]]})
