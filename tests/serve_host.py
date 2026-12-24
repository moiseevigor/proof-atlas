"""Run with the installed wheel and one or more trusted repository paths."""

import json
from pathlib import Path
import signal
import subprocess
import sys
from urllib.request import urlopen
from urllib.error import HTTPError

from proof_atlas import project_source, read


def check_host(path):
    with project_source(path) as edition:
        index = (edition / "atlas.json").read_bytes()
    process = subprocess.Popen(
        [sys.executable, "-m", "proof_atlas", "serve", "--port", "0"],
        cwd=path,
        stdout=subprocess.PIPE,
        text=True,
    )
    try:
        url = process.stdout.readline().strip()
        assert url.startswith("http://127.0.0.1:")
        for name, expected in (("app.js", read("app.js")), ("atlas.json", index)):
            with urlopen(url + name, timeout=10) as body:
                assert body.read() == expected
        try:
            urlopen(url + ".git/config", timeout=10).close()
        except HTTPError as error:
            assert error.code == 404
        else:
            raise AssertionError("Unexpected repository metadata in site")
        print(path, len(json.loads(index)), "declarations")
    finally:
        if process.poll() is None:
            process.send_signal(signal.SIGINT)
        assert process.wait(timeout=15) == 0


if __name__ == "__main__":
    for repo in sys.argv[1:]:
        check_host(Path(repo).resolve())
