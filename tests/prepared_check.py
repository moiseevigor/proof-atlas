"""Compare a prepared edition with every member of its data-only ZIP in a fresh process."""

import argparse
from pathlib import Path
from time import perf_counter
from zipfile import ZipFile

from proof_atlas.edition import PreparedEdition


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--pin", required=True)
    args = parser.parse_args()
    start = perf_counter()
    edition = PreparedEdition(args.directory, pin=args.pin)
    loaded = perf_counter()
    count = edition.check_files()
    checked = perf_counter()
    with ZipFile(args.archive) as source:
        names = source.namelist()
        if len(set(names)) != count or len(names) != count:
            raise ValueError("Unexpected archive file list")
        for name in names:
            if source.read(name) != edition.read(name):
                raise ValueError(f"Different content for {name}")
    print(args.archive.stem, count, f"load {loaded-start:.5f} s, verify {checked-loaded:.5f} s")


if __name__ == "__main__":
    main()
