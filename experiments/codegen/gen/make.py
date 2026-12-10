"""Writes RaveGen.lean: the toolchain's own LeanIR.lean with two changes, so
that it loads full code-generation data for every imported module instead of
signatures only. The toolchain's file is not copied into the repository."""
import subprocess, sys, pathlib
here = pathlib.Path(__file__).parent
sysroot = subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True, cwd=here).stdout.strip()
s = (pathlib.Path(sysroot) / "src/lean/LeanIR.lean").read_text()
changes = [
    ("let imports := #[{ module := modName, importAll := true : Import }]",
     "let imports := #[{ module := modName, importAll := true, isMeta := true : Import }]", 1),
    ("(loadIRSig := true)", "(loadIRSig := false)", 2),
]
for old, new, count in changes:
    if s.count(old) != count:
        sys.exit(f"LeanIR.lean has changed: expected {count} of {old!r}, found {s.count(old)}")
    s = s.replace(old, new)
(here / "RaveGen.lean").write_text(s)
