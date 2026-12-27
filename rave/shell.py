"""Observations and actions: git plumbing, the build, the two executables."""

from __future__ import annotations

import hashlib
import json
import os
import re
import resource
import shutil
import signal
import stat
import subprocess
import tempfile
import time
import tomllib
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
MODULE_DIRS = ("Spec", "Iface", "Lib", "Contrib")
#: Where contributed modules live. Everything else a project imports is
#: trusted: the toolchain, its dependencies and its own `Spec`.
CONTRIBUTED = ("Iface", "Lib", "Contrib", "Link")
#: What a tree needs besides `Spec/` to be built with nothing contributed in it.
TRUSTED_FILES = ("lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain", "rave.toml")


class ShellError(RuntimeError):
    """Something the shell could not do. Never a verdict on a contribution."""


def bin_dir() -> Path:
    return Path(os.environ.get("RAVE_BIN", HERE / ".lake" / "build" / "bin"))


def tool(name: str) -> Path:
    """One of rave's own programs. They are built, not shipped."""
    exe = bin_dir() / name
    if not exe.is_file():
        how = (f"RAVE_BIN is {bin_dir()}, and {name} is not there" if os.environ.get("RAVE_BIN") else
               f"run `lake build` in {HERE} (or set RAVE_BIN to where its programs are)")
        raise ShellError(f"rave is not built: {how}")
    return exe


def tool_env() -> dict:
    env = dict(os.environ)
    elan = Path.home() / ".elan" / "bin"
    if elan.is_dir() and str(elan) not in env.get("PATH", ""):
        env["PATH"] = f"{elan}{os.pathsep}{env.get('PATH', '')}"
    return env


def core(request: dict) -> dict:
    """Ask the core. One request, one reply."""
    r = subprocess.run([str(tool("rave-core"))], input=json.dumps(request), capture_output=True, text=True)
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

    def export(self, treeish: str, dest: Path, paths: list[str] | None = None) -> None:
        """Write the tree out, or only `paths` of it."""
        dest.mkdir(parents=True, exist_ok=True)
        tar = self.git("archive", "--format=tar", treeish, *(["--", *paths] if paths else [])).stdout
        subprocess.run(["tar", "-x", "-C", str(dest)], input=tar, check=True)

    def config(self, commit: str) -> dict:
        return tomllib.loads(self.read(commit, "rave.toml").decode())


def modules_in(files: list[str]) -> list[str]:
    return [module_of(f) for f in files
            if f.endswith(".lean") and f.split("/")[0] in MODULE_DIRS]


#: The exit status `run_bounded` gives a command it had to stop.
TIMED_OUT = 124
#: What `run_bounded` gives for a command that took more memory than it may.
TOO_LARGE = 125


def held(pid: int) -> int:
    """The memory that the process `pid` and all it started hold, in bytes:
    what they wrote to, and not the files they only map to read."""
    kib, under = {}, {}
    for status in Path("/proc").glob("[0-9]*/status"):
        try:
            of = dict(re.findall(r"^(PPid|RssAnon|RssShmem|VmSwap):\s*(\d+)", status.read_text(), re.M))
        except OSError:
            continue                         # it has ended
        one = int(status.parent.name)
        under.setdefault(int(of.pop("PPid", 0)), []).append(one)
        kib[one] = sum(map(int, of.values()))
    total, todo = 0, [pid]
    while todo:
        one = todo.pop()
        total += kib.get(one, 0)
        todo += under.get(one, [])
    return total * 1024


def run_bounded(cmd: list[str], cwd: Path, timeout: float, env: dict | None = None,
                split: bool = False, memory: int | None = None):
    """Run in its own process group and leave nothing of it running. Gives
    the exit status and the output; with `split`, what was written to the
    standard output and to the standard error apart. With `memory`, it is
    looked at twice a second, and stopped once it and what it started hold
    more bytes than that together."""
    p = subprocess.Popen(cmd, cwd=cwd, env={**tool_env(), **(env or {})}, stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE if split else subprocess.STDOUT,
                         start_new_session=True)
    end = time.monotonic() + timeout
    try:
        while True:
            left = max(0, end - time.monotonic())
            try:
                out, err = p.communicate(timeout=min(left, 0.5) if memory else left)
                rc = p.returncode
                break
            except subprocess.TimeoutExpired:
                if memory and held(p.pid) > memory:
                    out = err = f"stopped: it held more than {memory / GB:g} GB of memory (RAVE_MAX_MEMORY_GB)".encode()
                    rc = TOO_LARGE
                    break
                if time.monotonic() >= end:
                    out, err, rc = b"timed out", b"timed out", TIMED_OUT
                    break
    finally:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        p.wait()
        for stream in (p.stdout, p.stderr):
            if stream:
                stream.close()
    if split:
        return rc, out.decode(errors="replace"), err.decode(errors="replace")
    return rc, out.decode(errors="replace")


#: For `deps`: the tree's own `.lake/packages`, taken as it is found.
OWN = object()


def build(dir: Path, modules: list[str], timeout: float = 900, confine: bool = False,
          deps=OWN) -> tuple[bool, str]:
    """Build `modules` in `dir`. With `confine`, the build is confined to
    `dir` and reads its dependencies at `deps` (see `run_confined`,
    `tree_reads`): that is for a tree with contributed code in it, whose
    build runs that code."""
    rc, out = build_status(dir, modules, timeout, confine, deps)
    return rc == 0, out


def build_status(dir: Path, modules: list[str], timeout: float = 900, confine: bool = False,
                 deps=OWN) -> tuple[int, str]:
    """`build`, giving the exit status: `TIMED_OUT` or `TOO_LARGE` if it had
    to be stopped."""
    if not modules:
        return 0, ""
    cmd = ["lake", "build", *[f"+{m}" for m in modules]]
    if not confine:
        return run_bounded(cmd, dir, timeout)
    if deps is OWN or shutil.which("bwrap") is None:
        return run_confined(cmd, dir, timeout, writable=[dir], readable=tree_reads(dir, deps))
    return run_bounded(confined_build(cmd, dir, deps), dir, timeout, memory=max_memory())


ERROR_AT = re.compile(r"^(?:error: \S+?\.lean:\d+:\d+: |\S+?\.lean:\d+:\d+: error: )")
NEXT_MESSAGE = re.compile(r"^(?:error|warning|info|trace)\b|^\S+?\.lean:\d+:\d+: |^[✖⚠ℹ✔]")


def first_errors(log: str, most: int = 3, each: int = 600) -> list[str]:
    """The first errors of a build's log that say where they are (file, line,
    column), each with the start of its message. The end of a log is often
    the middle of a goal; what failed and where is above it."""
    out, lines = [], log.splitlines()
    for i, line in enumerate(lines):
        if len(out) == most:
            break
        if ERROR_AT.match(line):
            j = i + 1
            while j < len(lines) and j - i < 12 and not NEXT_MESSAGE.match(lines[j]):
                j += 1
            text = "\n".join(lines[i:j]).rstrip()
            out.append(text if len(text) <= each else text[:each] + " ...")
    return out


def unbuilt(build: Path, modules: list[str]) -> list[str]:
    """Those of `modules` the build directory `build` has no compiled file for."""
    return [m for m in modules
            if not (build / "lib" / "lean" / (m.replace(".", "/") + ".olean")).is_file()]


def build_what_builds(dir: Path, modules: list[str], timeout: float = 900, deps=OWN) -> tuple[list[str], str]:
    """Build `modules` in the tree `dir`, confined, and say which of them
    did not get built, with the log of the last attempt. One module that
    fails, or never ends, does not stop the others: the build is run again
    on what is left until a run adds nothing."""
    left, log = list(modules), ""
    while left:
        rc, log = build_status(dir, left, timeout, confine=True, deps=deps)
        still = unbuilt(dir / ".lake" / "build", left) if plain_build_dir(dir) else left
        if rc == 0 or set(still) == set(left):
            return still, log
        left = still
    return [], log


def link_tree(src: Path, dest: Path) -> None:
    """`dest` as a copy of the tree `src`, sharing file contents where the
    file system allows it."""
    dest.parent.mkdir(parents=True, exist_ok=True)
    if subprocess.run(["cp", "-al", str(src), str(dest)], capture_output=True).returncode != 0:
        remove(dest)
        shutil.copytree(src, dest, symlinks=True)


# How many modules one run of the probe reads. The probe keeps what it has
# loaded until it ends (about 150 MB a module over a specification of a few
# thousand lines): 93 modules in one run took 13.9 GB.
PROBE_BATCH = 8


def probe(path: str, modules: list[str], config: dict, timeout: float = 900) -> list[dict]:
    """What the compiled modules found on the search path `path` contain, as
    the trusted probe reads them. The probe is run as it is, not through the
    build tool of the tree it reads, and can write nowhere. It must answer
    for each module asked about, once and in order, and end well: anything
    else is a failure to observe, never an observation. The modules are read
    `PROBE_BATCH` to a run, each run answering for exactly its own; `timeout`
    bounds all the runs together."""
    if not modules:
        return []
    allowed = core({"op": "config", "config": config})["extensions"]
    deadline = time.monotonic() + timeout
    probes: list[dict] = []
    with tempfile.NamedTemporaryFile("w", suffix=".txt") as f:
        f.write("\n".join(allowed) + "\n")
        f.flush()
        readable = [Path(f.name), *map(Path, filter(None, path.split(os.pathsep)))]
        for i in range(0, len(modules), PROBE_BATCH):
            batch = modules[i:i + PROBE_BATCH]
            left = deadline - time.monotonic()
            if left <= 0:
                raise ShellError("the probe failed (timeout): out of time before every module was read")
            cmd = [str(tool("rave-probe")), "--extensions", f.name, *batch]
            rc, out, err = run_confined(cmd, HERE, left, env={"LEAN_PATH": path}, split=True,
                                        readable=readable)
            if rc != 0:
                raise ShellError(f"the probe failed ({rc}):\n{(err or out)[-2000:]}")
            try:
                answers = [json.loads(line) for line in out.splitlines()]
            except json.JSONDecodeError:
                raise ShellError(f"the probe's answer cannot be read:\n{out[-2000:]}")
            if [p.get("module") if isinstance(p, dict) else None for p in answers] != batch:
                raise ShellError("the probe did not answer for exactly the modules it was asked about")
            probes += answers
    return probes


def strong_check(dir: Path, config: str, paranoid: bool, timeout: float = 3600,
                 export: Path | None = None) -> tuple[str, str]:
    """Run Lean's own judge, `lake comparator`, on a challenge and a solution
    in `dir`. With `export`, that file is the solution it judges, so the
    judge and the program generator read the same text. The outcome is one
    of: `accepted`; `rejected`; `unavailable`, when the judge cannot run
    here at all (it needs the `bwrap` sandbox); `error`, when it was started
    and did not come to a verdict (it was stopped at the time limit, or
    ended in a way that is neither of its two answers)."""
    if shutil.which("bwrap") is None:
        return "unavailable", "bwrap is not installed"
    cmd = ["lake", "comparator", "--config", config] + (["--paranoid"] if paranoid else [])
    if export is not None:
        cmd += ["--solution-from-export", str(export)]
    rc, out = run_bounded(cmd, dir, timeout)
    return {0: "accepted", 1: "rejected"}.get(rc, "error"), out


def search_path(build: Path, packages: Path | None) -> str:
    """Where the compiled modules are, given a build directory and the
    directory of the dependencies. A tree reaches its dependencies through
    a link; their directories are named here as they really are."""
    dirs = [build / "lib" / "lean"]
    if packages is not None:
        dirs += sorted(Path(os.path.realpath(d)) for d in packages.glob("*/.lake/build/lib/lean"))
    return os.pathsep.join(str(d) for d in dirs)


def lean_path(dir: Path, deps=OWN) -> str:
    """Where the compiled modules of a built tree and its dependencies are."""
    return search_path(dir / ".lake" / "build", dir / ".lake" / "packages" if deps is OWN else deps)


def tree_reads(dir: Path, deps=OWN) -> list[Path]:
    """What a command working in the tree `dir` has to be able to read: the
    tree and its dependencies. Those are at `deps` (nowhere, for `None`).
    A tree that contributed code has built in is asked nothing: its link to
    them is whatever that code left there. Only for a tree the caller made
    itself is the link followed (`OWN`)."""
    if deps is not OWN:
        return [dir] + ([Path(deps)] if deps else [])
    packages = dir / ".lake" / "packages"
    return [dir] + ([Path(os.path.realpath(packages))] if packages.is_symlink() else [])


#: The system's own directories, which a confined command may read.
SYSTEM_DIRS = ("/usr", "/bin", "/sbin", "/lib", "/lib32", "/lib64", "/libx32", "/etc")
#: What a confined command is told of the environment it is started from.
ENV_KEPT = ("PATH", "HOME", "LANG", "LC_ALL", "TZ", "ELAN_HOME")


def toolchain_dirs() -> list[Path]:
    """Where Lean is installed, and the gate's own executables."""
    env = tool_env()
    dirs = [Path(env.get("ELAN_HOME") or Path.home() / ".elan"), bin_dir()]
    for tool in ("lake", "lean", "leanc"):
        found = shutil.which(tool, path=env["PATH"])
        if found:
            dirs += [Path(found).parent, Path(found).resolve().parent.parent]
    kept = []
    for d in dirs:
        inside = any(str(d) == s or str(d).startswith(s + "/") for s in SYSTEM_DIRS)
        if d.is_dir() and d not in kept and not inside and d not in (Path("/"), Path.home()):
            kept.append(d)
    return kept


#: Where a build of contributed code looks for programs, after Lean's.
FIXED_PATH = "/usr/local/bin:/usr/bin:/bin"

GB = 1 << 30


def _limit(var: str, default: int) -> int | None:
    """The limit the variable `var` sets; None if it says `none`."""
    value = os.environ.get(var, "").strip() or str(default)
    if value == "none":
        return None
    if not value.isdecimal() or int(value) == 0:
        raise ShellError(f"{var} is a whole number above 0, or `none`: {value}")
    return int(value)


def max_memory() -> int | None:
    """How much memory all the processes of a confined command may hold
    together: three quarters of the machine's, unless `RAVE_MAX_MEMORY_GB`
    says otherwise. `run_bounded` watches it."""
    machine = os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES")
    most = _limit("RAVE_MAX_MEMORY_GB", max(1, machine * 3 // 4 // GB))
    return most and most * GB


def limits() -> dict[str, int]:
    """What the system holds each confined process to, by the names `prlimit`
    has: the size of a file it writes, and how many processes and threads
    there are at once. They are there to stop code that takes all it can,
    and are far above what Lean needs. The number of processes grows with
    the machine: Lake starts a compiler for each processor, and each of
    those a thread for each.

    There is none for memory. The system can limit what a process asks for
    and not what it uses, and Lean asks for 1 GB for the stack of each
    thread: a file that only imports `Lean` asks for 8 GB and uses 0.1."""
    n = os.cpu_count() or 1
    kept = {}
    for name, kind, var, default, unit in (
            ("fsize", resource.RLIMIT_FSIZE, "RAVE_MAX_FILE_GB", 4, GB),
            ("nproc", resource.RLIMIT_NPROC, "RAVE_MAX_PROCESSES", max(4096, 2 * n * (n + 8)), 1)):
        if most := _limit(var, default):
            # A limit the system has set already can be lowered here and not raised.
            there = resource.getrlimit(kind)[1]
            kept[name] = most * unit if there == resource.RLIM_INFINITY else min(most * unit, there)
    return kept


def limited(cmd: list[str]) -> list[str]:
    """`cmd` under `limits`, for use inside the sandbox: there, and not
    outside it, the processes counted are the sandbox's own and not all of
    the user's."""
    most = limits()
    if not most:
        return cmd
    prlimit = shutil.which("prlimit", path=FIXED_PATH)
    if prlimit is None:
        raise ShellError("confined commands are limited with `prlimit` (the util-linux package), which is not installed")
    return [prlimit, *[f"--{name}={value}" for name, value in most.items()], "--", *cmd]


def _confined(env: dict, more: list[str] = ()) -> list[str]:
    """The start of every confined command: no network, its own process
    table, no terminal and no shared memory of anyone else's, only `env` of
    the environment, the system's directories."""
    args = ["bwrap", "--unshare-net", "--unshare-pid", "--unshare-ipc", "--new-session", "--die-with-parent",
            *more, "--clearenv"]
    for k, v in env.items():
        args += ["--setenv", k, v]
    args += ["--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp"]
    for d in SYSTEM_DIRS:
        if os.path.islink(d):
            args += ["--symlink", os.readlink(d), d]
        elif os.path.isdir(d):
            args += ["--ro-bind", d, d]
    return args


def confined(cmd: list[str], cwd: Path, writable: list[Path], readable: list[Path] = (),
             env: dict | None = None) -> list[str]:
    """`cmd` as `bwrap` runs it confined; see `run_confined`."""
    kept = {k: v for k, v in tool_env().items() if k in ENV_KEPT}
    args = _confined({**kept, **(env or {})})
    for r in [*toolchain_dirs(), Path(cwd), *readable]:
        if os.path.exists(r):
            args += ["--ro-bind", str(r), str(r)]
    for w in writable:
        args += ["--bind", str(w), str(w)]
    return args + ["--chdir", str(cwd)] + limited(cmd)


#: Where a build of contributed code finds its tree, the dependencies, the
#: Lean installation and its home directory: the same on every machine.
TREE_AT, DEPS_AT, ELAN_AT, HOME_AT = "/rave/tree", "/rave/deps", "/rave/elan", "/rave/home"


def confined_build(cmd: list[str], dir: Path, deps: Path | None) -> list[str]:
    """`cmd` as `bwrap` runs it to build the tree `dir`, which holds
    contributed code: confined as by `run_confined`, and shown the same
    machine wherever it runs. The tree is at `TREE_AT` and writable, the
    dependencies at `DEPS_AT`, Lean at `ELAN_AT`, the home directory is
    empty, and the environment is fixed. A build runs the code of the files
    it builds, and that code can look around; a file whose build depends on
    what it sees would build on one machine and not on another. Here it
    sees no path, variable or name that is this machine's own. It still
    sees the system's directories, which Lean needs, and how fast and how
    large the machine is.

    Lean is put at `ELAN_AT` when it is installed by `elan`, which is what
    is known to work from any path. Otherwise its directories are shown
    where they are."""
    tools = tool_env()
    elan = Path(tools.get("ELAN_HOME") or Path.home() / ".elan")
    lake = shutil.which("lake", path=tools["PATH"])
    env = {"HOME": HOME_AT, "LANG": "C.UTF-8", "TZ": "UTC", "PATH": FIXED_PATH}
    binds = []
    if lake and Path(lake).parent == elan / "bin":
        env.update(ELAN_HOME=ELAN_AT, PATH=f"{ELAN_AT}/bin:{FIXED_PATH}")
        binds += ["--ro-bind", str(elan), ELAN_AT]
    else:
        gate = bin_dir()
        found = [d for d in toolchain_dirs() if d != gate and d != elan]
        if lake:
            env["PATH"] = f"{Path(lake).parent}:{FIXED_PATH}"
        for d in found:
            binds += ["--ro-bind", str(d), str(d)]
    args = _confined(env, ["--unshare-uts", "--hostname", "rave"])
    args += binds + ["--tmpfs", HOME_AT, "--bind", str(dir), TREE_AT]
    if deps:
        args += ["--ro-bind", str(deps), DEPS_AT]
    return args + ["--chdir", TREE_AT] + limited(cmd)


def run_confined(cmd: list[str], cwd: Path, timeout: float, writable: list[Path] = (),
                 readable: list[Path] = (), env: dict | None = None, split: bool = False):
    """Run `cmd` where it can do little. It sees the system's directories,
    the Lean installation, the gate's executables, `cwd` and `readable`,
    all read-only, and `writable`; nothing else of the machine's files is
    there for it. It has no network, what `limits` and `max_memory` say
    of the machine, its own process table (so nothing it
    starts is left running when it ends), and of the environment only a few
    harmless variables and `env`. This is what `bwrap` gives; where it is
    not installed, `cmd` runs unconfined."""
    if shutil.which("bwrap") is None:
        return run_bounded(cmd, cwd, timeout, env=env, split=split)
    return run_bounded(confined(cmd, cwd, writable, readable, env), cwd, timeout, split=split,
                       memory=max_memory())


def uses(export: Path, term: str, timeout: float = 900) -> list[int]:
    """The contributions whose terms `term` depends on in the export, through
    any number of steps: read off the text the judge is given, by trusted
    code that only reads."""
    cmd = [str(tool("rave-gen")), "uses", "--export", str(export), "--root", term]
    rc, out, err = run_confined(cmd, HERE, timeout, readable=[export], split=True)
    lines = [l for l in out.splitlines() if l.startswith("{")]
    reply = json.loads(lines[-1]) if lines else {}
    if rc != 0 or not reply.get("ok"):
        raise ShellError(f"the export could not be read: {reply.get('error', err)[-2000:]}")
    ids = []
    for name in reply["uses"]:
        m = re.fullmatch(r"Contrib\.P([1-9][0-9]*)\.term", name)
        if m is None:
            raise ShellError(f"the export holds a term no contribution can have: {name}")
        ids.append(int(m.group(1)))
    return sorted(ids)


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def export_root(dir: Path, module: str, term: str, out: Path, timeout: float = 900,
                deps=OWN) -> tuple[bool, str]:
    """Write `term` of `module`, as built in `dir`, out as text: the export
    the judge and the generator read. This loads files a build that ran
    contributed code wrote, so it is confined and its output is only text."""
    out.mkdir(parents=True, exist_ok=True)
    cmd = [str(tool("rave-export")), module, term, str(out / "main.export"),
           str(out / "twins.export"), str(out / "hints.json"), *CONTRIBUTED]
    rc, log = run_confined(cmd, dir, timeout, writable=[out], readable=tree_reads(dir, deps),
                           env={"LEAN_PATH": lean_path(dir, deps)})
    if rc != 0:
        return False, log
    # Trusted steps write beside these files later. So the directory must
    # hold the three files and nothing else, each a plain file: no name is
    # left that could lead a later write somewhere else.
    left = sorted(os.listdir(out))
    plain = all(stat.S_ISREG(os.lstat(out / name).st_mode) for name in left)
    if left != ["hints.json", "main.export", "twins.export"] or not plain:
        return False, f"the export left something that is not its output: {left}"
    return True, log


def generate(tdir: Path, out: Path, imports: list[str], term: str, root: str, run: str,
             module: str, timeout: float = 900) -> dict:
    """Build the program of a root from its export. `tdir` is a tree with
    nothing contributed in it: only there are modules built and loaded, and
    only its object files are linked beside the generated one."""
    def ours(m: str) -> bool:
        path = m.replace(".", "/") + ".lean"
        return (tdir / path).is_file() or any((tdir / ".lake" / "packages").glob(f"*/{path}"))

    def obj(m: str) -> Path | None:
        path = m.replace(".", "/") + ".c.o.export"
        found = [tdir / ".lake" / "build" / "ir" / path]
        found += list((tdir / ".lake" / "packages").glob(f"*/.lake/build/ir/{path}"))
        return next((f for f in found if f.is_file()), None)

    ok, log = build(tdir, [m for m in imports if ours(m)], timeout)
    if not ok:
        return {"ok": False, "reason": "the trusted modules do not build", "detail": log[-2000:]}
    c = out / "program.c"
    cmd = [str(tool("rave-gen")), "--export", str(out / "main.export"),
           "--twins", str(out / "twins.export"), "--hints", str(out / "hints.json"),
           "--root", term, "--type", root, "--run", run, "--module", module, "--c", str(c)]
    for m in imports:
        cmd += ["--import", m]
    rc, text = run_confined(cmd, tdir, timeout, writable=[out], env={"LEAN_PATH": lean_path(tdir)})
    lines = [l for l in text.splitlines() if l.startswith("{")]
    report = json.loads(lines[-1]) if lines else {"ok": False, "error": text[-2000:]}
    if rc != 0 or not report.get("ok"):
        return {"ok": False, "reason": "no program could be generated", "detail": report.get("error", text)[-2000:]}
    linked = [m for m in report["modules"] if ours(m)]
    if linked:
        rc, log = run_bounded(["lake", "build", *[f"+{m}:c.o.export" for m in linked]], tdir, timeout)
        if rc != 0:
            return {"ok": False, "reason": "the trusted modules do not compile to code", "detail": log[-2000:]}
    objects = [obj(m) for m in linked]
    if None in objects:
        return {"ok": False, "reason": "an object file of a trusted module is missing",
                "detail": linked[objects.index(None)]}
    exe = out / "program"
    for step in (["leanc", "-c", "-o", str(out / "program.o"), str(c), "-O3", "-DNDEBUG"],
                 ["leanc", "-o", str(exe), str(out / "program.o"), *map(str, objects)]):
        rc, log = run_bounded(step, tdir, timeout)
        if rc != 0:
            return {"ok": False, "reason": "the generated code does not compile", "detail": log[-2000:]}
    (out / "program.o").unlink()
    (out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    return {"ok": True, "run": run, "generator": "rave-gen",
            "sha256": digest(exe), "c_sha256": digest(c), "export_sha256": digest(out / "main.export"),
            "definitions_added": report["added"], "definitions_compiled": len(report["compiled"]),
            "not_compiled": [s["name"] for s in report["skipped"]],
            "recursive_copies": report["twins"], "axioms": report["axioms"]}


def toolchain() -> str:
    return (HERE / "lean-toolchain").read_text().strip()


#: What `artifacts` says of something that is not a plain file.
NOT_A_FILE = "not a plain file"


def artifacts(build: Path, copy_to: Path | None = None) -> dict[str, str]:
    """A digest of every file under the build directory `build`. A build
    that ran contributed code wrote these, so nothing here follows a link:
    a link, or anything else that is not a plain file or a directory, is
    reported as `NOT_A_FILE` and never opened. With `copy_to`, the plain
    files are also copied there, the bytes that were digested and no others."""
    out = {}
    if not build.is_dir() or build.is_symlink():
        return out
    for at, dirs, files in os.walk(build, followlinks=False):
        here = Path(at)
        for d in list(dirs):
            if (here / d).is_symlink():
                out[str((here / d).relative_to(build))] = NOT_A_FILE
                dirs.remove(d)
        for name in files:
            f = here / name
            rel = str(f.relative_to(build))
            try:
                fd = os.open(f, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
            except OSError:
                out[rel] = NOT_A_FILE
                continue
            with os.fdopen(fd, "rb") as src:
                info = os.fstat(src.fileno())
                if not stat.S_ISREG(info.st_mode):
                    out[rel] = NOT_A_FILE
                    continue
                h = hashlib.sha256()
                dest = None
                if copy_to is not None:
                    (copy_to / rel).parent.mkdir(parents=True, exist_ok=True)
                    dest = open(copy_to / rel, "wb")
                try:
                    while chunk := src.read(1 << 20):
                        h.update(chunk)
                        if dest:
                            dest.write(chunk)
                finally:
                    if dest:
                        dest.close()
                        os.utime(copy_to / rel, ns=(info.st_atime_ns, info.st_mtime_ns))
                out[rel] = h.hexdigest()
    return dict(sorted(out.items()))


def plain_build_dir(dir: Path) -> bool:
    """The way to the build directory of the tree `dir` leads through no link."""
    lake = dir / ".lake"
    return not lake.is_symlink() and not (lake / "build").is_symlink()


def tree_artifacts(dir: Path, copy_to: Path | None = None) -> dict[str, str]:
    """`artifacts` of the build directory of the tree `dir`: nothing, if the
    way to it leads through a link."""
    if not plain_build_dir(dir):
        return {}
    return artifacts(dir / ".lake" / "build", copy_to)


def changed(before: dict[str, str], after: dict[str, str]) -> list[str]:
    """What a build did that it may not do: files that were there before it
    and are now different or gone, and anything that is not a plain file."""
    return sorted({f for f, h in before.items() if after.get(f) != h}
                  | {f for f, h in after.items() if h == NOT_A_FILE})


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
