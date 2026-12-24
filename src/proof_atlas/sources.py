"""Resolve a trusted edition without copying a host repository into the reader."""

from contextlib import contextmanager
from pathlib import Path
import shutil
import stat
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from .contract import CONFIG

# Only these data directories participate in discovery. Never scan a checkout.
LAYOUTS = ("atlas", "atlas/pyramid/public", "se2/pyramid/public")


def locate(root):
    root = Path(root)
    if (root / CONFIG).is_file():
        return root
    matches = []
    for layout in LAYOUTS:
        path = root / layout
        if (path / CONFIG).is_file():
            if any(
                (root / part).is_symlink()
                for part in (Path(layout), *Path(layout).parents)
                if part != Path(".")
            ):
                raise ValueError("Symlink in project layout")
            matches.append(path)
    if not matches:
        raise ValueError(f"{root}: missing {CONFIG}. Select a ProofAtlas/2 folder or ZIP.")
    if len(matches) > 1:
        raise ValueError("Select one ProofAtlas/2 edition explicitly: " + ", ".join(map(str, matches)))
    return matches[0]


def unpack_project(source, directory):
    # Archive members must form one data tree. Do not silently flatten a repository.
    with ZipFile(source) as archive:
        members = []
        seen = set()
        for item in archive.infolist():
            name = item.filename
            parts = name.removesuffix("/").split("/")
            kind = stat.S_IFMT(item.external_attr >> 16)
            if (
                item.orig_filename != name
                or "\\" in name
                or ":" in name
                or any(part in ("", ".", "..") for part in parts)
                or kind not in (0, stat.S_IFDIR if item.is_dir() else stat.S_IFREG)
                or item.flag_bits & 1
            ):
                raise ValueError(f"Invalid project ZIP member: {name}")
            key = tuple(parts)
            if key in seen:
                raise ValueError(f"Duplicate project ZIP member: {name}")
            seen.add(key)
            if not item.is_dir():
                members.append((parts, item))

        roots = [parts[:-1] for parts, _ in members if parts[-1] == CONFIG]
        if len(roots) != 1 or len(roots[0]) > 1:
            raise ValueError(f"Expected one {CONFIG} at ZIP root or inside one enclosing folder")
        prefix = roots[0]
        for parts, item in members:
            if parts[: len(prefix)] != prefix or len(parts) == len(prefix):
                raise ValueError("File outside the project ZIP folder")
            target = directory.joinpath(*parts[len(prefix) :])
            target.parent.mkdir(parents=True, exist_ok=True)
            with archive.open(item) as src, target.open("xb") as dest:
                shutil.copyfileobj(src, dest)


@contextmanager
def project_source(source="."):
    """Yield a data path for validate/build/pack. Temporary ZIP files expire at exit."""
    if isinstance(source, (str, Path)):
        source = Path(source)
        if not source.is_file():
            yield locate(source)
            return
    with TemporaryDirectory(prefix="proof-atlas-") as tmp:
        directory = Path(tmp)
        unpack_project(source, directory)
        yield directory
