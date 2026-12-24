import gzip
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from zipfile import ZipFile

from proof_atlas import CONFIG, project, starter, study
from proof_atlas.chain_attachment import check_attachment, check_packets, embed
from proof_atlas.joint_paths import evidence
from proof_atlas.replay import canonical, sha


class PortableChains(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / CONFIG).write_bytes(b"{}\n")
        (self.root / "terms").mkdir()
        self.books = [
            dict(
                claims=[dict(ids=[0], cites={"1": 1}), dict(ids=[1], cites={"2": 1}), dict(ids=[2])],
                passages=[],
            )
        ]
        self.terms = []
        for i, j in enumerate([3, 2, 2, 1]):
            data = canonical(
                dict(name=str(i), kind=[4], payloads=[dict(name=str(j))], children=[[]], value=0, type=0)
            )
            file = "helper-3" if i == 3 else i
            (self.root / f"terms/{file}.gz").write_bytes(gzip.compress(data))
            self.terms.append(
                dict(
                    name=str(i),
                    module="Example",
                    hash="module",
                    sha=sha(data),
                    links=dict(type={}, value={"2": ""} if i == 1 else {}),
                )
            )
        steps = [dict(origin=i, target=j, route="value") for i, j in ((0, 3), (3, 1), (1, 2))]
        self.row = dict(
            book=0, origin=0, middle=1, target=2, previous="gap", common=[1], left=steps[:2], right=steps[2:]
        )
        joint = evidence(
            self.terms,
            steps,
            [dict(name=str(i), statement="True") for i in range(4)],
            [dict(arguments=[], result="True") for _ in steps],
        )
        self.report = dict(
            indexes={"atlas.json": "a", "books.json": "b"},
            indexed=3,
            theorems=4,
            modules={"Example": "module"},
            helpers={"3": self.terms.pop()},
            witnesses=[self.row],
            joint=joint,
        )
        embed(self.root, self.report)
        self.config = json.loads((self.root / CONFIG).read_bytes())
        self.rows = [
            dict(path=k, sha256=v)
            for k, v in (self.report["indexes"] | self.config["chainEvidence"]["packets"]).items()
        ]

    def check(self):
        data = canonical(self.report)
        self.config["chainEvidence"].update(report=data.decode(), sha256=sha(data))
        check_attachment(self.config, self.rows, self.terms, self.books)
        check_packets(self.root, self.config, self.terms, self.books)

    def test_roundtrip(self):
        self.check()

    def test_hide_unrelated_file(self):
        self.config["chainEvidence"]["packets"]["atlas.json"] = "a"
        with self.assertRaisesRegex(ValueError, "manifest"):
            self.check()

    def test_splice(self):
        self.row["left"][1]["origin"] = 1
        with self.assertRaisesRegex(ValueError, "Disconnected"):
            self.check()

    def test_wrong_occurrence(self):
        del self.report["joint"]
        self.row["left"][0]["route"] = "value/body"
        with self.assertRaisesRegex(ValueError, "occurrence"):
            self.check()

    def test_wrong_joint(self):
        self.report["joint"]["calls"][1]["target"] = 2
        with self.assertRaisesRegex(ValueError, "Joint"):
            self.check()

    def test_attach_replay_after_scan(self):
        source = self.root / "project"
        starter.init(source, example="replay")
        original = (source / CONFIG).read_bytes()
        terms = json.loads((source / "atlas.json").read_bytes())
        embed(
            source,
            dict(
                indexes={p: sha((source / p).read_bytes()) for p in ("books.json", "atlas.json")},
                indexed=len(terms),
                modules={t["module"]: t["hash"] for t in terms},
                helpers={},
                witnesses=[],
            ),
        )
        report = self.root / "report.json"
        report.write_bytes(canonical(study.read_plan("replay")["reports"][1]))
        archive = self.root / "edition.zip"
        project.pack(source, archive, report=report)
        with ZipFile(archive) as z:
            self.assertEqual(json.loads(z.read(CONFIG))["replayEvidence"]["original"].encode(), original)
            z.extractall(self.root / "copy")
        project.pack(self.root / "copy", self.root / "again.zip", report=report)
        self.assertEqual(archive.read_bytes(), (self.root / "again.zip").read_bytes())
