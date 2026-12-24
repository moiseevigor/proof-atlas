"""Validated editions for hosts serving a trusted article."""

from functools import cache
import hashlib
import json
import re
from pathlib import Path
from types import MappingProxyType

from . import FILES, INDEX, project_source, read, template
from .project import validate


@cache
def _reader():
    pins = template()["files"]
    assets = {name: read(name) for name in FILES}
    for name, body in assets.items():
        if hashlib.sha256(body).hexdigest() != pins[name]:
            raise ValueError(f"Reader asset changed during loading: {name}")
    return MappingProxyType(assets)


class Edition:
    """Load once at startup. Resolve only exact asset names, without runtime filesystem lookups."""

    def __init__(self, source="."):
        self._reader = _reader()
        data = {}
        with project_source(source) as root:
            for row in validate(root, packets=True):
                name = row["path"]
                body = (Path(root) / name).read_bytes()
                if hashlib.sha256(body).hexdigest() != row["sha256"]:
                    raise ValueError(f"Edition changed during loading: {name}")
                data[name] = body
        self._data = MappingProxyType(data)

    def read(self, name):
        """Return bytes for an exact reader or data name. An empty path selects the homepage."""
        if name == "":
            name = "index.html"
        if name in self._reader:
            return self._reader[name]
        return self._project_file(name)

    def _project_file(self, name):
        return self._data.get(name)


def _digest(body):
    return hashlib.sha256(body).hexdigest()


def _reader_digest():
    return _digest(json.dumps(template()["files"], sort_keys=True).encode())


def prepare(source, output):
    """Validate a trusted edition and return the pin to store separately in host configuration."""
    output = Path(output)
    with project_source(source) as root:
        if root.resolve() in output.resolve().parents:
            raise ValueError("Keep the prepared edition outside the data folder")
        rows = validate(root, packets=True)
        output.mkdir(parents=True)
        objects = output / "objects"
        objects.mkdir()
        files = {}
        written = set()
        for row in rows:
            name, digest = row["path"], row["sha256"]
            body = (root / name).read_bytes()
            if _digest(body) != digest:
                raise ValueError(f"Edition changed during preparation: {name}")
            if digest not in written:
                with (objects / digest).open("xb") as target:
                    target.write(body)
                written.add(digest)
            files[name] = digest
    manifest = dict(schema="proof-atlas-host/1", reader=_reader_digest(), files=files)
    raw = json.dumps(manifest, sort_keys=True, separators=(",", ":")).encode()
    with (output / "manifest.json").open("xb") as target:
        target.write(raw)
    return _digest(raw)


class EditionUnavailable(OSError):
    """A prepared asset is missing or differs from the reviewed bytes."""


class PreparedEdition(Edition):
    """Use a separately pinned manifest and check requested bytes before returning them."""

    def __init__(self, directory, *, pin):
        root = Path(directory).resolve()
        raw = (root / "manifest.json").read_bytes()
        if _digest(raw) != pin:
            raise ValueError("Prepared edition does not match the host pin")
        manifest = json.loads(raw)
        if manifest["schema"] != "proof-atlas-host/1" or manifest["reader"] != _reader_digest():
            raise ValueError("Prepared edition requires a different reader or format")
        self._reader = _reader()
        self._objects = root / "objects"
        self._files = MappingProxyType(manifest["files"])
        if not set(INDEX).issubset(self._files) or FILES.intersection(self._files):
            raise ValueError("Invalid prepared edition asset list")
        if not all(isinstance(d, str) and re.fullmatch("[0-9a-f]{64}", d) for d in self._files.values()):
            raise ValueError("Invalid prepared file digest")

    def _project_file(self, name):
        digest = self._files.get(name)
        if digest is None:
            return None
        try:
            body = (self._objects / digest).read_bytes()
        except OSError as exc:
            raise EditionUnavailable(f"Missing prepared asset: {name}") from exc
        if _digest(body) != digest:
            raise EditionUnavailable(f"Changed prepared asset: {name}")
        return body

    def check_files(self):
        """Check storage before routing traffic. Future reads still verify every file."""
        for name in self._files:
            self._project_file(name)
        return len(self._files)
