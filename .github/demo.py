"""A stand-in for a project on a hosting service, for the action's own test:
a bare repository holding the toy project, two pull requests as the service
names them (`refs/pull/<n>/head`), and a clone as a job's checkout would be.
Prints `NAME=value` lines for the job's environment."""

import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(HERE), str(HERE / "tests")]

from sources import pos  # noqa: E402
from support import make_project, offer  # noqa: E402

dir = Path(sys.argv[1])
dir.mkdir(parents=True)
origin, _ = make_project(dir)
start = origin.rev("refs/heads/main")
heads = {1: offer(origin, start, {"Contrib/P1.lean": pos(1)}),
         2: offer(origin, start, {"Spec/Extra.lean": "module\n"})}
for n, head in heads.items():
    origin.git("update-ref", f"refs/pull/{n}/head", head)
    print(f"HEAD{n}={head}")
subprocess.run(["git", "clone", "-q", str(origin.path), str(dir / "clone")], check=True)
print(f"ORIGIN={origin.path}")
print(f"CLONE={dir / 'clone'}")
