#!/usr/bin/env python3
"""Programs for roots of a project that depends on Mathlib.

    python3 experiments/mathlib/run.py WORKDIR

WORKDIR gets a copy of `project/`, Mathlib with its prebuilt cache (about
7.4 GB, fetched once), and a second tree that holds the specification alone.
For each root: build the link, export its term, have the judge check the
export in the second tree, generate the program there, run it.

This drives the exporter and the generator directly. The same project goes
through the bot in tests/test_mathlib.py.
"""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent))

from rave import shell  # noqa: E402

#: revision, root, the module of `run`, what the generator imports (every
#: module the contributed files import that is not itself contributed).
ROOTS = [
    ("R1", "Spec.Factor", "Spec.FactorMain", ["Spec.Factor", "Spec.FactorMain"]),
    ("R2", "Spec.SumSq", "Spec.SumSqMain", ["Mathlib.Tactic", "Spec.SumSq", "Spec.SumSqMain"]),
    ("R4", "Spec.Report", "Spec.ReportMain", ["Mathlib", "Spec.Report", "Spec.ReportMain"]),
    ("R6", "Spec.Report", "Spec.ReportMain", ["Mathlib", "Spec.Report", "Spec.ReportMain"]),
]
TRUSTED = ["Spec", "lakefile.toml", "lake-manifest.json", "lean-toolchain"]


def sh(cmd: list[str], cwd: Path, timeout: float = 7200) -> str:
    rc, out = shell.run_bounded(cmd, cwd, timeout)
    if rc != 0:
        sys.exit(f"{' '.join(cmd)} failed in {cwd}:\n{out[-3000:]}")
    return out


def lines(cmd: list[str], cwd: Path) -> list[str]:
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=600).stdout.splitlines()


def main(work: Path) -> int:
    project, trusted = work / "project", work / "trusted"
    for src in HERE.joinpath("project").iterdir():
        dst = project / src.name
        if src.is_dir():
            shutil.copytree(src, dst, dirs_exist_ok=True)
        else:
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)
    if not (project / ".lake" / "packages" / "mathlib").is_dir():
        print("fetching Mathlib and its cache ...", flush=True)
        sh(["lake", "update"], project)
    # The second tree: the specification, the challenges, and the
    # dependencies as files of its own (Comparator's sandbox does not follow
    # a link out of the tree). No contributed file is ever put here.
    for name in TRUSTED:
        src = project / name
        if src.is_dir():
            shutil.copytree(src, trusted / name, dirs_exist_ok=True)
        else:
            trusted.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, trusted / name)
    (trusted / "Link").mkdir(exist_ok=True)
    for f in (project / "Link").iterdir():
        if f.name.startswith("C") or f.name.endswith(".json"):
            shutil.copy2(f, trusted / "Link" / f.name)
    if not (trusted / ".lake" / "packages").is_dir():
        (trusted / ".lake").mkdir(exist_ok=True)
        sh(["cp", "-al", str(project / ".lake" / "packages"), str(trusted / ".lake" / "packages")], work)

    failures = []

    def check(what: str, ok: bool) -> None:
        print(f"  {'ok  ' if ok else 'FAIL'} {what}", flush=True)
        if not ok:
            failures.append(what)

    for rev, root, entry, imports in ROOTS:
        print(f"{rev}: {root}", flush=True)
        out = work / "out" / rev
        shell.remove(out)
        t = time.time()
        sh(["lake", "build", f"+Link.{rev}", f"+{entry}"], project)
        ok, log = shell.export_root(project, f"Link.{rev}", f"Link.{rev}.term", out, 3600)
        if not ok:
            sys.exit(log[-3000:])
        size = (out / "main.export").stat().st_size
        print(f"  export: {size / 1e6:.1f} MB in {time.time() - t:.0f} s", flush=True)
        t = time.time()
        verdict, log = shell.strong_check(trusted, f"Link/{rev}.comparator.json", True,
                                          export=out / "main.export")
        if verdict == "unavailable":
            print("  judge: not run (needs bwrap)")
        else:
            check(f"judge accepts ({time.time() - t:.0f} s)", verdict == "accepted")
        t = time.time()
        p = shell.generate(trusted, out, imports, f"Link.{rev}.term", root, f"{entry}.run",
                           f"RaveProgram.{rev}", 7200)
        if not p["ok"]:
            check(f"program: {p['reason']} {p.get('detail', '')[-1500:]}", False)
            continue
        report = json.loads((out / "report.json").read_text())
        exe = out / "program"
        print(f"  program: {time.time() - t:.0f} s, {exe.stat().st_size / 1e6:.0f} MB, "
              f"{len(report['modules'])} modules, {p['definitions_added']} definitions added, "
              f"{p['definitions_compiled']} compiled", flush=True)
        if rev == "R1":
            check("factors", lines([str(exe), "360", "97", "600851475143"], work)
                  == ["360 = [2, 2, 2, 3, 3, 5]", "97 = [97]", "600851475143 = [71, 839, 1471, 6857]"])
        elif rev == "R2":
            check("sums of squares", lines([str(exe), "10", "100"], work) == ["10: 385", "100: 338350"])
        elif rev == "R4":
            ordinary = lines(["lake", "env", "lean", "--run", "Ref4.lean", "a", "bb"], project)
            check(f"same {len(ordinary)} lines as an ordinary build",
                  len(ordinary) == 18 and lines([str(exe), "a", "bb"], work) == ordinary)
        else:
            ordinary = lines(["lake", "env", "lean", "--run", "Ref6.lean"], project)
            check("the ordinary build runs the replaced code", ordinary == ["f 42"])
            check("the program runs the checked term", lines([str(exe)], work) == ["f 1"])
    print("failures:", failures or "none")
    return 1 if failures else 0


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    sys.exit(main(Path(sys.argv[1]).resolve()))
