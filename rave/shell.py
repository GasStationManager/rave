"""Observations and actions: git plumbing, the build, the two executables."""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import signal
import subprocess
import tempfile
import tomllib
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
MODULE_DIRS = ("Spec", "Iface", "Lib", "Contrib")


class ShellError(RuntimeError):
    """Something the shell could not do. Never a verdict on a contribution."""


def bin_dir() -> Path:
    return Path(os.environ.get("RAVE_BIN", HERE / ".lake" / "build" / "bin"))


def tool_env() -> dict:
    env = dict(os.environ)
    elan = Path.home() / ".elan" / "bin"
    if elan.is_dir() and str(elan) not in env.get("PATH", ""):
        env["PATH"] = f"{elan}{os.pathsep}{env.get('PATH', '')}"
    return env


def core(request: dict) -> dict:
    """Ask the core. One request, one reply."""
    exe = bin_dir() / "rave-core"
    r = subprocess.run([str(exe)], input=json.dumps(request), capture_output=True, text=True)
    if r.returncode != 0:
        raise ShellError(f"rave-core: {r.stderr.strip()}")
    return json.loads(r.stdout)


def module_of(path: str) -> str:
    return path[: -len(".lean")].replace("/", ".")


class Hub:
    """The shared repository, used through plumbing only: nothing here needs
    a checkout, and nothing moves a ref except `cas`."""

    def __init__(self, path: Path | str):
        self.path = Path(path)

    def git(self, *args: str, input: bytes | None = None, env: dict | None = None,
            check: bool = True) -> subprocess.CompletedProcess:
        r = subprocess.run(["git", "-C", str(self.path), *args], input=input,
                           capture_output=True, env={**os.environ, **(env or {})})
        if check and r.returncode != 0:
            raise ShellError(f"git {' '.join(args)}: {r.stderr.decode().strip()}")
        return r

    def out(self, *args: str, **kw) -> str:
        return self.git(*args, **kw).stdout.decode().strip()

    def rev(self, name: str) -> str:
        return self.out("rev-parse", "--verify", f"{name}^{{commit}}")

    def files(self, commit: str) -> list[str]:
        raw = self.git("ls-tree", "-r", "-z", "--name-only", commit).stdout.decode()
        return [p for p in raw.split("\0") if p]

    def read(self, commit: str, path: str) -> bytes:
        return self.git("cat-file", "blob", f"{commit}:{path}").stdout

    def merge_tree(self, main: str, head: str) -> str | None:
        """The tree a merge of `head` into `main` would have, or None."""
        r = self.git("merge-tree", "--write-tree", main, head, check=False)
        return r.stdout.decode().split("\n")[0].strip() if r.returncode == 0 else None

    def changes(self, old: str, new: str) -> list[dict]:
        """What `new` changes against `old`, file by file."""
        raw = self.git("diff-tree", "-r", "--no-renames", "--raw", "-z", old, new).stdout.decode()
        parts = [p for p in raw.split("\0") if p]
        out = []
        for meta, path in zip(parts[0::2], parts[1::2]):
            _, mode, _, blob, status = meta.lstrip(":").split(" ")
            out.append({"path": path, "status": status, "mode": mode, "blob": blob})
        return out

    def commit_tree(self, tree: str, parents: list[str], message: str) -> str:
        args = ["commit-tree", tree, "-m", message]
        for p in parents:
            args += ["-p", p]
        ident = {"GIT_AUTHOR_NAME": "rave-bot", "GIT_AUTHOR_EMAIL": "rave-bot@localhost",
                 "GIT_COMMITTER_NAME": "rave-bot", "GIT_COMMITTER_EMAIL": "rave-bot@localhost"}
        return self.out(*args, env=ident)

    def edit_tree(self, commit: str | None, add: dict[str, bytes], remove: list[str],
                  modes: dict[str, str] | None = None) -> str:
        """The tree of `commit` (or the empty tree) with files added and removed."""
        with tempfile.TemporaryDirectory() as tmp:
            env = {"GIT_INDEX_FILE": str(Path(tmp) / "index")}
            self.git("read-tree", commit or "--empty", env=env)
            for path, data in add.items():
                blob = self.out("hash-object", "-w", "--stdin", input=data)
                mode = (modes or {}).get(path, "100644")
                self.git("update-index", "--add", "--cacheinfo", f"{mode},{blob},{path}", env=env)
            if remove:
                gone = "".join(f"0 {'0' * 40}\t{path}\n" for path in remove)
                self.git("update-index", "--index-info", input=gone.encode(), env=env)
            return self.out("write-tree", env=env)

    def cas(self, ref: str, new: str, old: str) -> bool:
        """Move `ref` to `new` only if it still is `old`."""
        return self.git("update-ref", ref, new, old, check=False).returncode == 0

    def export(self, treeish: str, dest: Path) -> None:
        dest.mkdir(parents=True, exist_ok=True)
        tar = self.git("archive", "--format=tar", treeish).stdout
        subprocess.run(["tar", "-x", "-C", str(dest)], input=tar, check=True)

    def config(self, commit: str) -> dict:
        return tomllib.loads(self.read(commit, "rave.toml").decode())


def modules_in(files: list[str]) -> list[str]:
    return [module_of(f) for f in files
            if f.endswith(".lean") and f.split("/")[0] in MODULE_DIRS]


def run_bounded(cmd: list[str], cwd: Path, timeout: float) -> tuple[int, str]:
    """Run in its own process group and leave nothing of it running."""
    p = subprocess.Popen(cmd, cwd=cwd, env=tool_env(), stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, start_new_session=True)
    try:
        out, _ = p.communicate(timeout=timeout)
        rc = p.returncode
    except subprocess.TimeoutExpired:
        out, rc = b"timed out", 124
    finally:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        p.wait()
    return rc, out.decode(errors="replace")


def build(dir: Path, modules: list[str], timeout: float = 900) -> tuple[bool, str]:
    if not modules:
        return True, ""
    rc, out = run_bounded(["lake", "build", *[f"+{m}" for m in modules]], dir, timeout)
    return rc == 0, out


def probe(dir: Path, modules: list[str], config: dict, timeout: float = 900) -> list[dict]:
    """What the compiled modules contain, as the trusted probe reads them."""
    if not modules:
        return []
    allowed = core({"op": "config", "config": config})["extensions"]
    with tempfile.NamedTemporaryFile("w", suffix=".txt") as f:
        f.write("\n".join(allowed) + "\n")
        f.flush()
        rc, out = run_bounded(["lake", "env", str(bin_dir() / "rave-probe"),
                               "--extensions", f.name, *modules], dir, timeout)
    probes = []
    for line in out.splitlines():
        if line.startswith("{"):
            probes.append(json.loads(line))
    seen = {p["module"] for p in probes}
    return probes + [{"module": m, "found": False} for m in modules if m not in seen]


def strong_check(dir: Path, config: str, paranoid: bool, timeout: float = 3600) -> tuple[bool | None, str]:
    """Run Lean's own judge, `lake comparator`, on a challenge and a solution
    in `dir`. True: accepted. False: rejected. None: it could not run here
    (it needs the `bwrap` sandbox)."""
    if shutil.which("bwrap") is None:
        return None, "bwrap is not installed"
    cmd = ["lake", "comparator", "--config", config] + (["--paranoid"] if paranoid else [])
    rc, out = run_bounded(cmd, dir, timeout)
    return {0: True, 1: False}.get(rc), out


def toolchain() -> str:
    return (HERE / "lean-toolchain").read_text().strip()


def compiled(dir: Path) -> dict[str, str]:
    """A digest of every compiled Lean file under `dir`."""
    root = dir / ".lake" / "build" / "lib"
    out = {}
    for f in sorted(root.rglob("*.olean*")) if root.is_dir() else []:
        out[str(f.relative_to(root))] = hashlib.sha256(f.read_bytes()).hexdigest()
    return out


def changed(before: dict[str, str], after: dict[str, str]) -> list[str]:
    return sorted(f for f, h in before.items() if after.get(f) != h)


def check_toolchain(hub: Hub, commit: str) -> None:
    ours = (HERE / "lean-toolchain").read_text().strip()
    theirs = hub.read(commit, "lean-toolchain").decode().strip()
    if ours != theirs:
        raise ShellError(f"the project is on {theirs}, the gate on {ours}")


def fresh_dir(parent: Path) -> Path:
    parent.mkdir(parents=True, exist_ok=True)
    return Path(tempfile.mkdtemp(dir=parent))


def remove(dir: Path) -> None:
    shutil.rmtree(dir, ignore_errors=True)
