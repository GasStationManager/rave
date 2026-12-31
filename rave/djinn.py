"""The Djinn backend: observations for the core, and the checks it asks for.

The shell re-runs `cargo check` for a plan and `cargo djinn verify` for a
fill or a composition. On the Verus proof backend a plan is also checked
against gate-generated child contracts. It never treats a contributor's
`djinn/report.toml` as evidence. Decisions stay in `RaveCore.Djinn`.
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import tempfile
import tomllib
from pathlib import Path

from .shell import ShellError, core, run_bounded

#: Djinn `pub fn name(...) -> r: Type` or `pub fn name(...)`.
FN = re.compile(
    r"pub\s+fn\s+([A-Za-z_][A-Za-z0-9_]*)\s*\((.*?)\)\s*(?:->\s*(?:[A-Za-z_][A-Za-z0-9_]*\s*:\s*)?([^\{]+))?\s*\{",
    re.S,
)

#: Aeneas / Mathlib modules a lowered Djinn proof may import. Used only when
#: a project sets `gate.profile = "aeneas"`; the Lean default is unchanged.
AENEAS_IMPORT_ROOTS = [
    "Init", "Std", "Lean", "Aeneas", "Mathlib", "Qq", "Aesop", "ProofWidgets",
    "Batteries", "Cli", "ImportGraph", "LeanSearchClient", "Plausible",
]
AENEAS_EXTRA_EXTENSIONS = [
    "Lean.Elab.PartialFixpoint.eqnInfoExt",
    "Lean.Meta.congrKindsExt",
    # Measured on Djinn's Aeneas translation of a while-loop (clamp, Lean 4.35):
    "rust_loop",
    "rust_loop_body",
    # A module docstring is common in generated and handwritten Djinn proofs:
    "_private.Lean.DocString.Extension.0.Lean.moduleDocExt",
]
#: Djinn's Lean audit allows this platform axiom in addition to Lean's three.
AENEAS_AXIOMS = ["propext", "Classical.choice", "Quot.sound", "Djinn.Vocab.platform_64"]

#: Official Verus release that matches rust-djinn's `vstd` pin.
VERUS_RELEASE = "0.2026.10.26.d17fbd0"
VSTD_PIN = "=0.0.0-2026-10-25-0158"
VERUS_ZIP_SHA256 = "361674d05f0c1b2c9c3f4d5bc56a8fb2ab9241ed0cceca27780668c292bb4940"

#: Same escape tokens Djinn's Verus audit refuses in implementer files.
VERUS_BANNED_IDENTS = {
    "unsafe", "assume", "admit", "axiom", "assume_specification", "external",
    "external_body", "external_fn_specification", "external_type_specification",
    "external_trait_specification", "external_trait_blanket",
    "external_trait_extension", "external_derive",
    "exec_allows_no_decreases_clause", "assume_termination", "trusted",
    "accept_recursive_types", "when_used_as_spec", "inline_air_stmt",
    "macro_rules", "macro_export", "cfg", "cfg_attr", "extern", "no_mangle",
    "link_section", "export_name", "link_name", "global_allocator",
    "panic_handler", "no_std", "no_core", "feature", "static", "Drop",
    "pervasive", "print_u64", "verus_verify", "verus_spec", "proof_with",
    "proof_decl", "dual_spec",
}
VERUS_BANNED_MACROS = {
    "include", "include_str", "include_bytes", "env", "option_env", "cfg",
    "file", "line", "column", "module_path", "concat", "stringify",
    "compile_error",
}


def is_djinn(cfg: dict) -> bool:
    return cfg.get("backend") == "djinn"


def proof_backend(cfg: dict) -> str:
    b = cfg.get("proof_backend") or (cfg.get("gate") or {}).get("proof_backend") or "lean"
    if b not in ("lean", "verus"):
        raise ShellError(f"unknown proof_backend {b}")
    return b


def apply_profile(cfg: dict) -> dict:
    """Expand an opt-in Aeneas profile into the Lean gate's lists.

    Default Lean projects are untouched. A project that asks for the profile
    still goes through the same gate; it only widens what that project allows.
    """
    gate = dict(cfg.get("gate") or {})
    if gate.get("profile") != "aeneas" and cfg.get("profile") != "aeneas":
        return cfg
    roots = list(gate.get("import_roots") or ["Init", "Std"])
    for r in AENEAS_IMPORT_ROOTS:
        if r not in roots:
            roots.append(r)
    extra = list(gate.get("extra_extensions") or [])
    for e in AENEAS_EXTRA_EXTENSIONS:
        if e not in extra:
            extra.append(e)
    axioms = list(gate.get("axioms") or ["propext", "Classical.choice", "Quot.sound"])
    for a in AENEAS_AXIOMS:
        if a not in axioms:
            axioms.append(a)
    gate.update(import_roots=roots, extra_extensions=extra, axioms=axioms)
    return {**cfg, "gate": gate}


def parse_fns(source: str) -> list[dict]:
    """The `pub fn` signatures of a Djinn specification file."""
    out = []
    for m in FN.finditer(source):
        name, args, ret = m.group(1), m.group(2).strip(), (m.group(3) or "()").strip()
        out.append({"name": name, "args": args, "ret": ret, "rust": rust_sig(name, args, ret)})
    return out


def rust_sig(name: str, args: str, ret: str) -> str:
    args = re.sub(r"\s+", " ", args).strip()
    ret = ret.strip() or "()"
    if ret == "()":
        return f"pub fn {name}({args})"
    return f"pub fn {name}({args}) -> {ret}"


def stub_fn(sig: dict) -> str:
    """A child placeholder: same signature, body `unimplemented!()`."""
    return f"{sig['rust']} {{\n    unimplemented!()\n}}\n"


def iface_name_of(path: str) -> str | None:
    parts = path.split("/")
    if len(parts) == 2 and parts[0] == "Spec" and parts[1].endswith(".rs"):
        return "Spec." + parts[1][:-3]
    if len(parts) == 3 and parts[0] == "Iface" and parts[2].endswith(".rs"):
        return f"Iface.{parts[1]}.{parts[2][:-3]}"
    return None


def fn_name_of_iface(iface: str) -> str:
    return iface.rsplit(".", 1)[-1]


def spec_path(tree: Path, iface: str) -> Path:
    if iface.startswith("Spec."):
        return tree / "Spec" / f"{iface.split('.', 1)[1]}.rs"
    if iface.startswith("Iface."):
        _, pr, name = iface.split(".", 2)
        return tree / "Iface" / pr / f"{name}.rs"
    raise ShellError(f"not a Djinn interface name: {iface}")


def spec_text(tree: Path, iface: str) -> str:
    path = spec_path(tree, iface)
    if not path.is_file():
        raise ShellError(f"no specification file for {iface}")
    return path.read_text()


def find_sig(tree: Path, iface: str) -> dict:
    """The signature of the interface's function, from its spec file."""
    path = spec_path(tree, iface)
    text = spec_text(tree, iface)
    fns = parse_fns(text)
    want = fn_name_of_iface(iface)
    for f in fns:
        if f["name"] == want:
            return f
    if len(fns) == 1:
        return fns[0]
    raise ShellError(f"{path} does not declare `pub fn {want}`")


def read_claim(tree: Path, pr: int) -> dict | None:
    path = tree / "Contrib" / f"P{pr}" / "claim.toml"
    if not path.is_file():
        return None
    try:
        claim = tomllib.loads(path.read_text())
    except tomllib.TOMLDecodeError:
        return None
    return claim


def claim_paths(files: list[str]) -> list[tuple[int, str]]:
    out = []
    for f in files:
        m = re.fullmatch(r"Contrib/P([1-9][0-9]*)/claim\.toml", f)
        if m:
            out.append((int(m.group(1)), f))
    return out


def ignore_reports(tree: Path) -> None:
    """Drop every report the contributor shipped. The gate re-runs verify."""
    for p in tree.rglob("report.toml"):
        if p.is_file():
            p.unlink()


def cargo() -> str:
    return shutil.which("cargo") or "cargo"


def djinn_cmd() -> list[str] | None:
    if shutil.which("cargo-djinn"):
        return ["cargo", "djinn"]
    env = os.environ.get("RAVE_DJINN")
    if env and Path(env).is_file():
        return [env]
    return None


def write_plan_crate(tree: Path, dest: Path, provides: str, requires: list[str], plan_src: str) -> None:
    """A crate with stub children and the plan, for `cargo check`."""
    dest.mkdir(parents=True, exist_ok=True)
    (dest / "src").mkdir(exist_ok=True)
    parent = find_sig(tree, provides)
    stubs = [stub_fn(find_sig(tree, r)) for r in requires]
    body = (
        "#![allow(dead_code, unused_variables, unused_imports)]\n"
        + "\n".join(stubs)
        + "\n"
        + plan_src
        + "\n"
    )
    # The plan must define the parent function.
    if f"fn {parent['name']}" not in plan_src:
        raise ShellError(f"the plan does not define `{parent['name']}`")
    (dest / "src" / "lib.rs").write_text(body)
    (dest / "Cargo.toml").write_text(
        '[package]\nname = "rave_djinn_plan"\nversion = "0.1.0"\nedition = "2021"\n'
        "[lib]\npath = \"src/lib.rs\"\n"
    )


def cargo_check(crate: Path, timeout: float) -> tuple[bool, str]:
    rc, log = run_bounded([cargo(), "check", "--offline", "--quiet"], crate, timeout)
    if rc != 0:
        # First check may need the index; retry without --offline if that was the issue.
        rc, log = run_bounded([cargo(), "check", "--quiet"], crate, timeout)
    return rc == 0, log if isinstance(log, str) else log.decode(errors="replace")


def plan_source(tree: Path, pr: int) -> str:
    root = tree / "Contrib" / f"P{pr}"
    for name in ("plan.rs", "src/lib.rs", "lib.rs"):
        p = root / name
        if p.is_file():
            return p.read_text()
    raise ShellError(f"Contrib/P{pr} has no plan.rs or src/lib.rs")


def fill_crate_dir(tree: Path, pr: int) -> Path:
    root = tree / "Contrib" / f"P{pr}"
    if (root / "Cargo.toml").is_file():
        return root
    raise ShellError(f"Contrib/P{pr} has no Cargo.toml")


def djinn_lib() -> Path | None:
    """The `djinn` crate the gate links fills against."""
    for key in ("RAVE_DJINN_LIB", "DJINN_LIB"):
        env = os.environ.get(key)
        if env and (Path(env) / "Cargo.toml").is_file():
            return Path(env)
    cmd = shutil.which("cargo-djinn")
    if cmd:
        # A checkout install keeps the crate next to cargo-djinn's sources.
        here = Path(cmd).resolve()
        for cand in (here.parent.parent / "rust-djinn",
                     Path("/tmp/src/rust-djinn/rust-djinn")):
            if (cand / "Cargo.toml").is_file():
                return cand
    fallback = Path("/tmp/src/rust-djinn/rust-djinn")
    return fallback if (fallback / "Cargo.toml").is_file() else None


def prepare_crate(crate: Path) -> None:
    """Point the crate at this machine's djinn library. Paths in a
    contribution are not trusted as tool locations."""
    manifest = crate / "Cargo.toml"
    if not manifest.is_file():
        raise ShellError(f"{crate} has no Cargo.toml")
    lib = djinn_lib()
    if lib is None:
        raise ShellError("the djinn crate is not installed; set RAVE_DJINN_LIB")
    text = manifest.read_text()
    current = re.search(r'djinn\s*=\s*\{[^}]*path\s*=\s*"([^"]+)"', text)
    if current:
        resolved = (crate / current.group(1)).resolve()
        if (resolved / "Cargo.toml").is_file():
            return
    text = re.sub(r'djinn\s*=\s*\{[^}]*\}', f'djinn = {{ path = "{lib}" }}', text, count=1)
    if "djinn" not in text:
        raise ShellError(f"{manifest} does not depend on djinn")
    manifest.write_text(text)


def verus_bin() -> str | None:
    """The pinned Verus driver. A contribution's `verus =` path is ignored."""
    cands = []
    for key in ("RAVE_VERUS", "DJINN_VERUS"):
        env = os.environ.get(key)
        if env:
            cands.append(env)
    which = shutil.which("verus")
    if which:
        cands.append(which)
    cands.append(str(Path.home() / ".local" / f"verus-{VERUS_RELEASE}" / "verus"))
    cands.append("/tmp/src/rust-djinn/tools/verus/verus")
    for cand in cands:
        if cand and Path(cand).is_file():
            return cand
    return None


def verus_release_ok(binary: str) -> bool:
    rc, log = run_bounded([binary, "--version"], Path(binary).resolve().parent, 30)
    text = log if isinstance(log, str) else log.decode(errors="replace")
    return rc == 0 and VERUS_RELEASE in text


def pin_verus(crate: Path) -> None:
    """Force the crate to the gate's Verus binary and `vstd` pin."""
    binary = verus_bin()
    if binary is None:
        raise ShellError("Verus is not installed; set RAVE_VERUS or DJINN_VERUS")
    if not verus_release_ok(binary):
        raise ShellError(f"Verus at {binary} is not release {VERUS_RELEASE}")
    manifest = crate / "Cargo.toml"
    text = manifest.read_text()
    if VSTD_PIN not in text and "0.0.0-2026-10-25-0158" not in text:
        raise ShellError(f"{manifest} must pin vstd = \"{VSTD_PIN}\"")
    if re.search(r'(?m)^\s*verus\s*=', text):
        text = re.sub(r'(?m)^\s*verus\s*=\s*"[^"]*"', f'verus = "{binary}"', text, count=1)
    elif "[package.metadata.djinn]" in text:
        text = text.replace("[package.metadata.djinn]",
                            f'[package.metadata.djinn]\nverus = "{binary}"', 1)
    else:
        text += f'\n[package.metadata.djinn]\nbackend = "verus"\nverus = "{binary}"\n'
    if "backend" not in text:
        text = text.replace("[package.metadata.djinn]",
                            '[package.metadata.djinn]\nbackend = "verus"', 1)
    manifest.write_text(text)


def audit_verus_text(text: str) -> str | None:
    """Return a banned token, or None. The lifetime `'static` is allowed."""
    cleaned = text.replace("'static", "")
    for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_]*", cleaned):
        if tok in VERUS_BANNED_IDENTS or "_VERUS_" in tok:
            return tok
    for mac in VERUS_BANNED_MACROS:
        if re.search(rf"\b{mac}\s*!", cleaned):
            return f"{mac}!"
    return None


def audit_verus_tree(root: Path) -> str | None:
    """Audit every regular file a contributor shipped, except reports."""
    if not root.exists():
        return None
    for path in sorted(root.rglob("*")):
        if not path.is_file() or path.name == "report.toml":
            continue
        if path.suffix not in {".rs", ".toml", ""} and path.name not in {"mod.rs"}:
            # Still read unknown files: a #[path] target can be any name.
            pass
        try:
            text = path.read_text()
        except UnicodeDecodeError:
            return f"{path.name} is not text"
        hit = audit_verus_text(text)
        if hit:
            return f"{path.relative_to(root)}: {hit}"
    return None


def crate_spec(crate: Path) -> str:
    path = crate / "src" / "spec.rs"
    if not path.is_file():
        raise ShellError(f"{crate} has no src/spec.rs")
    return path.read_text()


def specs_match(expected: str, got: str) -> bool:
    """The fill or assembled crate must use the interface text, not a weaker one."""
    def norm(s: str) -> str:
        return re.sub(r"\s+", " ", s).strip()
    return norm(expected) == norm(got)


def fill_solution(tree: Path, fid: int, backend: str = "lean") -> str:
    root = tree / "Contrib" / f"P{fid}"
    cands = []
    if backend == "verus":
        cands.append(root / "djinn" / "verus" / "solution" / "mod.rs")
    cands.extend((root / "djinn" / "solution" / "mod.rs", root / "src" / "lib.rs",
                  root / "fill.rs", root / "solution.rs"))
    for cand in cands:
        if cand.is_file():
            return cand.read_text()
    raise ShellError(f"fill P{fid} has no Rust solution")


def _sandbox_gitconfig() -> Path | None:
    """Djinn's Lean sandbox can read ~/.gitconfig and not rewrite package remotes.
    A GitHub `insteadOf` rewrite makes sandboxed `lake` try to write `.git/config`
    and fail. Return a temporary config without such rewrites, or None."""
    home = Path.home() / ".gitconfig"
    if not home.is_file():
        return None
    text = home.read_text()
    if "insteadof" not in text.lower():
        return None
    tmp = Path(tempfile.mkdtemp(prefix="rave-gitconfig-")) / "gitconfig"
    tmp.write_text("[user]\n\tname = rave-gate\n\temail = rave-gate@example.invalid\n")
    return tmp


def run_verify(crate: Path, backend: str, timeout: float) -> tuple[bool, str]:
    """Re-run Djinn's verifier. A shipped report is ignored."""
    ignore_reports(crate)
    cmd = djinn_cmd()
    if cmd is None:
        return False, "cargo-djinn is not installed; the gate cannot re-run verification"
    try:
        prepare_crate(crate)
        if backend == "verus":
            pin_verus(crate)
    except ShellError as e:
        return False, str(e)
    args = [*cmd, "verify"]
    env = None
    if backend == "verus":
        args += ["--backend", "verus"]
        binary = verus_bin()
        env = {"DJINN_VERUS": binary or "", "RAVE_VERUS": binary or ""}
    # Djinn's Lean sandbox may read ~/.gitconfig and nothing else of Git's
    # configuration. An `insteadOf` rewrite makes sandboxed lake try to write
    # a package remote and fail. Swap in a config without such rewrites for
    # the length of this verify, then put the original back.
    clean = _sandbox_gitconfig()
    home_cfg = Path.home() / ".gitconfig"
    saved = None
    try:
        if clean is not None:
            saved = home_cfg.read_text()
            home_cfg.write_text(clean.read_text())
        rc, log = run_bounded(args, crate, timeout, env=env)
    finally:
        if saved is not None:
            home_cfg.write_text(saved)
        if clean is not None:
            shutil.rmtree(clean.parent, ignore_errors=True)
    text = log if isinstance(log, str) else log.decode(errors="replace")
    # `cargo djinn verify` exits 0 only on PASS. A leftover report is ignored.
    return rc == 0, text


def merged_spec(tree: Path, provides: str, requires: list[str]) -> str:
    """Parent specification plus the children's, so an assembled crate can
    call `crate::spec::<child>` and re-check each child against its interface."""
    parts = [spec_text(tree, iface) for iface in requires]
    parts.append(spec_text(tree, provides))
    # Each interface file imports the macro. Repeating that import in one
    # module makes rustc refuse to resolve `djinn::djinn`.
    body = "\n\n".join(parts)
    lines = []
    seen_import = False
    for line in body.splitlines():
        if line.strip() == "use djinn::djinn;":
            if seen_import:
                continue
            seen_import = True
        lines.append(line)
    if not seen_import:
        lines.insert(0, "use djinn::djinn;")
    return "\n".join(lines) + "\n"


def assemble(tree: Path, dest: Path, provides: str, plan_pr: int, fills: dict[str, int],
             composition_pr: int, backend: str = "lean",
             requires: list[str] | None = None) -> Path:
    """Build a Djinn crate: child solutions, the plan, the parent spec, and
    the composition contribution's proofs."""
    dest.mkdir(parents=True, exist_ok=True)
    (dest / "src").mkdir(exist_ok=True)
    parts = [fill_solution(tree, fid, backend) for fid in fills.values()]
    parts.append(plan_source(tree, plan_pr))
    if backend == "verus":
        # One solution module: Djinn and rustc see every function in one `verus!`.
        parts = [
            "use vstd::prelude::*;\n\nverus! {\n"
            + "\n".join(verus_block_body(p) for p in parts)
            + "\n} // verus!\n"
        ]
    (dest / "src" / "lib.rs").write_text("pub mod spec;\ndjinn::solution!();\n")
    src = tree / "Contrib" / f"P{composition_pr}"
    cargo = src / "Cargo.toml"
    ns = "".join(p.capitalize() for p in fn_name_of_iface(provides).split("_")) or "RaveLink"
    if backend == "verus":
        (dest / "djinn" / "verus" / "solution").mkdir(parents=True, exist_ok=True)
        (dest / "djinn" / "verus" / "solution" / "mod.rs").write_text("\n\n".join(parts) + "\n")
        kids = requires if requires is not None else list(fills)
        (dest / "src" / "spec.rs").write_text(merged_spec(tree, provides, kids))
        if cargo.is_file():
            (dest / "Cargo.toml").write_text(cargo.read_text())
        else:
            binary = verus_bin() or "verus"
            (dest / "Cargo.toml").write_text(
                '[package]\nname = "rave_djinn_link"\nversion = "0.1.0"\nedition = "2021"\n\n'
                f'[dependencies]\ndjinn = {{ path = "DJINN_LIB" }}\nvstd = "{VSTD_PIN}"\n\n'
                '[package.metadata.djinn]\nspec = "src/spec.rs"\n'
                f'namespace = "{ns}"\nbackend = "verus"\nverus = "{binary}"\n'
            )
        proofs = src / "djinn" / "verus" / "src" / "proofs.rs"
        if proofs.is_file():
            (dest / "djinn" / "verus" / "src").mkdir(parents=True, exist_ok=True)
            shutil.copy2(proofs, dest / "djinn" / "verus" / "src" / "proofs.rs")
        helpers = src / "djinn" / "verus" / "src" / "proofs"
        if helpers.is_dir():
            shutil.copytree(helpers, dest / "djinn" / "verus" / "src" / "proofs", dirs_exist_ok=True)
        return dest
    (dest / "djinn" / "solution").mkdir(parents=True, exist_ok=True)
    (dest / "djinn" / "solution" / "mod.rs").write_text("\n\n".join(parts) + "\n")
    (dest / "src" / "spec.rs").write_text(spec_text(tree, provides))
    if cargo.is_file():
        (dest / "Cargo.toml").write_text(cargo.read_text())
    else:
        (dest / "Cargo.toml").write_text(
            '[package]\nname = "rave_djinn_link"\nversion = "0.1.0"\nedition = "2021"\n\n'
            '[dependencies]\ndjinn = { path = "DJINN_LIB" }\n\n'
            '[package.metadata.charon]\npreset = "aeneas"\n\n'
            f'[package.metadata.djinn]\nspec = "src/spec.rs"\nnamespace = "{ns}"\n'
        )
    proofs = src / "djinn" / "proofs"
    if proofs.is_dir():
        shutil.copytree(proofs, dest / "djinn" / "proofs", dirs_exist_ok=True)
    return dest


def write_verus_plan_crate(tree: Path, dest: Path, provides: str, requires: list[str],
                          plan_src: str) -> None:
    """A crate the plan can type-check in: child signatures as `unimplemented!` stubs."""
    dest.mkdir(parents=True, exist_ok=True)
    (dest / "src").mkdir(exist_ok=True)
    parent = find_sig(tree, provides)
    if f"fn {parent['name']}" not in plan_src:
        raise ShellError(f"the plan does not define `{parent['name']}`")
    stubs = []
    for iface in requires:
        sig = find_sig(tree, iface)
        stubs.append(f"    {sig['rust']} {{\n        unimplemented!()\n    }}\n")
    (dest / "src" / "spec.rs").write_text(
        "#![allow(dead_code, unused_variables, unused_imports)]\n" + "".join(stubs)
    )
    # A plan file may start with `//!` module docs. Those are not legal after
    # `pub mod spec`, so the type-check crate keeps them as ordinary comments.
    checked = "\n".join(
        ("//" + line[3:] if line.startswith("//!") else line)
        for line in plan_src.splitlines()
    )
    (dest / "src" / "lib.rs").write_text("pub mod spec;\n" + checked + "\n")
    lib = djinn_lib()
    if lib is None:
        raise ShellError("the djinn crate is not installed; set RAVE_DJINN_LIB")
    (dest / "Cargo.toml").write_text(
        '[package]\nname = "rave_djinn_plan"\nversion = "0.1.0"\nedition = "2021"\n\n'
        f'[dependencies]\ndjinn = {{ path = "{lib}" }}\nvstd = "{VSTD_PIN}"\n'
    )


def _dummy_child(sig: dict) -> str:
    return f"{sig['rust']} {{\n    loop {{}}\n}}\n"


def verus_block_body(src: str) -> str:
    """The items inside a solution's `verus!` block, or the source itself."""
    m = re.search(r"verus!\s*\{(.*)\}\s*(?://\s*verus!)?\s*$", src, re.S)
    return m.group(1) if m else src


def placeholder_child_stubs(spec_rs: str, children: list[str]) -> str:
    """Turn Djinn's generated child stubs into contract-only placeholders.

    The signature and `requires`/`ensures` stay exactly as Djinn emitted them
    from the interface. Only the body, which called an unimplemented child,
    is replaced. The contributor never writes these stubs.
    """
    text = spec_rs
    for name in children:
        call = re.search(
            rf"pub fn {re.escape(name)}\b[\s\S]*?\{{\s*crate::solution::{re.escape(name)}\([^)]*\)\s*;?\s*\}}",
            text,
        )
        if not call:
            raise ShellError(f"Djinn did not emit a contract stub for `{name}`")
        block = call.group(0)
        rewritten = re.sub(
            rf"crate::solution::{re.escape(name)}\([^)]*\)\s*;?",
            "unimplemented!()",
            block,
            count=1,
        )
        rewritten = rewritten.replace(
            f"pub fn {name}",
            f"#[verifier::external_body]\npub fn {name}",
            1,
        )
        text = text.replace(block, rewritten, 1)
        # `incr` is a prefix of `incr_all`: look for the call, not the substring.
        if f"crate::solution::{name}(" in text:
            raise ShellError(f"child stub `{name}` still calls a solution")
    return text


def verus_modular_plan(tree: Path, provides: str, requires: list[str], plan_src: str,
                       timeout: float) -> tuple[bool, str]:
    """Check the plan against the children's contracts, before they are filled.

    Djinn emits contract stubs only for implemented functions and its verify
    runs Verus with `--no-cheating`, which refuses `external_body`. The gate
    therefore:
    1. translates the parent and child interfaces with Djinn, so the contracts
       are Djinn's lowering, not a reimplementation;
    2. replaces each child stub body with a gate-written `external_body`
       placeholder that keeps that contract;
    3. audits the contributor plan for the same escapes Djinn bans;
    4. runs the pinned Verus on the plan against those contracts.

    `--no-cheating` stays off only because the gate's own placeholders use
    `external_body`. Contributor files are refused if they contain that token
    or any other escape. The parent is still not solved until a later
    composition re-runs `cargo djinn verify --backend verus` with
    `--no-cheating` on the assembled crate.
    """
    hit = audit_verus_text(plan_src)
    if hit:
        return False, f"plan audit refused `{hit}`"
    binary = verus_bin()
    if binary is None or not verus_release_ok(binary):
        return False, "pinned Verus is not installed"
    cmd = djinn_cmd()
    if cmd is None:
        return False, "cargo-djinn is not installed"
    work = Path(tempfile.mkdtemp(prefix="rave-verus-plan-"))
    try:
        (work / "src").mkdir()
        (work / "djinn" / "verus" / "solution").mkdir(parents=True)
        lib = djinn_lib()
        if lib is None:
            return False, "the djinn crate is not installed"
        (work / "Cargo.toml").write_text(
            '[package]\nname = "rave_verus_plan"\nversion = "0.1.0"\nedition = "2021"\n\n'
            f'[dependencies]\ndjinn = {{ path = "{lib}" }}\nvstd = "{VSTD_PIN}"\n\n'
            '[package.metadata.djinn]\nspec = "src/spec.rs"\nnamespace = "RavePlan"\n'
            f'backend = "verus"\nverus = "{binary}"\n'
        )
        (work / "src" / "lib.rs").write_text("pub mod spec;\ndjinn::solution!();\n")
        (work / "src" / "spec.rs").write_text(merged_spec(tree, provides, requires))
        dummies = [_dummy_child(find_sig(tree, iface)) for iface in requires]
        # Djinn reads the implemented names from the solution. One `verus!`
        # block, so the plan's functions are visible next to the dummies.
        (work / "djinn" / "verus" / "solution" / "mod.rs").write_text(
            "use vstd::prelude::*;\n\nverus! {\n\n"
            + "\n".join(dummies)
            + "\n"
            + verus_block_body(plan_src)
            + "\n} // verus!\n"
        )
        rc, log = run_bounded([*cmd, "translate", "--backend", "verus"], work, timeout,
                              env={"DJINN_VERUS": binary})
        if rc != 0:
            return False, log if isinstance(log, str) else str(log)
        mirror = work / "djinn" / "verus" / "src" / "spec.rs"
        if not mirror.is_file():
            return False, "translate did not write the Verus specification mirror"
        children = [fn_name_of_iface(iface) for iface in requires]
        mirror.write_text(placeholder_child_stubs(mirror.read_text(), children))
        (work / "djinn" / "verus" / "solution" / "mod.rs").write_text(plan_src)
        # Drop implementer proofs: this check is the plan against child contracts,
        # not the unambiguity obligations of interfaces that are not being filled.
        proofs = work / "djinn" / "verus" / "src" / "proofs.rs"
        if proofs.is_file():
            proofs.write_text(
                "#![allow(unused_imports)]\nuse vstd::prelude::*;\nverus! {\n} // verus!\n"
            )
        # obligations.rs calls crate::proofs::*; keep the crate verifying the
        # implementation stubs only by not requiring those proof calls.
        # If obligations still call missing proofs, fall back to a direct check
        # of the parent stub by running Verus on the verification crate after
        # emptying obligations that call proofs.
        obl = work / "djinn" / "verus" / "src" / "obligations.rs"
        if obl.is_file():
            obl.write_text(
                "#![allow(unused_imports)]\nuse vstd::prelude::*;\nverus! {\n} // verus!\n"
            )
        vdir = work / "djinn" / "verus"
        rc, log = run_bounded(
            [binary, "--crate-type=lib", "src/lib.rs", "--edition=2021",
             "--crate-name", "rave_verus_plan", "--multiple-errors", "4",
             "--triggers-mode", "silent"],
            vdir, timeout,
        )
        text = log if isinstance(log, str) else log.decode(errors="replace")
        ok = rc == 0 and "0 errors" in text
        return ok, text
    except ShellError as e:
        return False, str(e)
    finally:
        shutil.rmtree(work, ignore_errors=True)


def observe_pr(tree: Path, pr: int, changes: list[dict], cfg: dict, timeout: float) -> dict:
    """Run the checks this pull request needs and return an observation."""
    paths = [c["path"] for c in changes]
    iface_files = [p for p in paths if p.startswith("Iface/") and p.endswith(".rs")]
    iface_ok = True
    for p in iface_files:
        text = (tree / p).read_text()
        name = p.rsplit("/", 1)[-1][:-3]
        fns = parse_fns(text)
        if not any(f["name"] == name for f in fns) and "djinn!" not in text:
            iface_ok = False
        if "djinn!" not in text and not fns:
            iface_ok = False

    contrib = any(p.startswith(f"Contrib/P{pr}/") for p in paths)
    if not contrib:
        return {
            "claim_ok": True, "kind": "interface", "provides": "", "requires": [],
            "iface_ok": iface_ok, "check_ok": True, "verify_ok": True, "report_ignored": True,
        }

    claim = read_claim(tree, pr)
    if claim is None:
        return {
            "claim_ok": False, "kind": "", "provides": "", "requires": [],
            "iface_ok": iface_ok, "check_ok": False, "verify_ok": False, "report_ignored": True,
        }
    kind = str(claim.get("kind", ""))
    provides = str(claim.get("provides", ""))
    requires = [str(x) for x in claim.get("requires", [])]
    obs = {
        "claim_ok": True, "kind": kind, "provides": provides, "requires": requires,
        "iface_ok": iface_ok, "check_ok": False, "verify_ok": False, "report_ignored": True,
    }
    ignore_reports(tree / "Contrib" / f"P{pr}")

    backend = proof_backend(cfg)
    if kind == "plan":
        work = Path(tempfile.mkdtemp(prefix="rave-djinn-plan-"))
        try:
            src = plan_source(tree, pr)
            if backend == "verus":
                write_verus_plan_crate(tree, work, provides, requires, src)
                ok, _ = cargo_check(work, timeout)
                if ok:
                    ok, _ = verus_modular_plan(tree, provides, requires, src, timeout)
                obs["check_ok"] = ok
            else:
                write_plan_crate(tree, work, provides, requires, src)
                ok, _ = cargo_check(work, timeout)
                obs["check_ok"] = ok
        except ShellError:
            obs["check_ok"] = False
        finally:
            shutil.rmtree(work, ignore_errors=True)
        # Optional: Charon/Aeneas on the stubbed plan, when the tools are there.
        obs["translated"] = try_translate(work if work.exists() else tree)
    elif kind == "fill":
        try:
            crate = fill_crate_dir(tree, pr)
            if backend == "verus":
                hit = audit_verus_tree(tree / "Contrib" / f"P{pr}")
                if hit:
                    raise ShellError(f"Verus audit refused {hit}")
            if not specs_match(spec_text(tree, provides), crate_spec(crate)):
                obs["verify_ok"] = False
            else:
                ok, _ = run_verify(crate, backend, timeout)
                obs["verify_ok"] = ok
        except ShellError:
            obs["verify_ok"] = False
    elif kind == "composition":
        work = Path(tempfile.mkdtemp(prefix="rave-djinn-comp-"))
        try:
            plan_pr = int(claim.get("plan", 0))
            fills = {str(k): int(v) for k, v in (claim.get("fills") or {}).items()}
            if plan_pr < 1 or set(fills) != set(requires):
                raise ShellError("a composition names the plan and one fill per child")
            plan_claim = read_claim(tree, plan_pr)
            if not plan_claim or plan_claim.get("kind") != "plan" or plan_claim.get("provides") != provides:
                raise ShellError("the named plan is not a merged plan for this interface")
            for iface, fid in fills.items():
                fill_claim = read_claim(tree, fid)
                if not fill_claim or fill_claim.get("kind") != "fill" or fill_claim.get("provides") != iface:
                    raise ShellError(f"P{fid} is not a merged fill of {iface}")
            if backend == "verus":
                hit = audit_verus_tree(tree / "Contrib" / f"P{pr}")
                if hit:
                    raise ShellError(f"Verus audit refused {hit}")
                plan_hit = audit_verus_text(plan_source(tree, plan_pr))
                if plan_hit:
                    raise ShellError(f"Verus audit refused plan `{plan_hit}`")
                for fid in fills.values():
                    fill_hit = audit_verus_tree(tree / "Contrib" / f"P{fid}")
                    if fill_hit:
                        raise ShellError(f"Verus audit refused fill {fill_hit}")
            assemble(tree, work, provides, plan_pr, fills, pr, backend, requires)
            if djinn_cmd() is None:
                obs["verify_ok"] = False
            else:
                ok, _ = run_verify(work, backend, timeout)
                obs["verify_ok"] = ok
        except (ShellError, ValueError):
            obs["verify_ok"] = False
        finally:
            shutil.rmtree(work, ignore_errors=True)
    return obs


def try_translate(crate: Path) -> bool | None:
    """Optional Charon/Aeneas smoke check. None when the tools are absent."""
    charon = os.environ.get("DJINN_CHARON") or shutil.which("charon")
    if not charon:
        return None
    return None  # translation of a stubbed plan is optional and not required


def manifests_from_tree(tree: Path, files: list[str], roots: list[str]) -> dict:
    claims = []
    for pr, _ in claim_paths(files):
        claim = read_claim(tree, pr)
        if claim is None:
            claims.append({"id": pr, "claim_ok": False, "kind": "", "provides": "",
                           "requires": [], "iface_ok": True, "check_ok": False,
                           "verify_ok": False, "report_ignored": True})
            continue
        kind = str(claim.get("kind", ""))
        claims.append({
            "id": pr, "claim_ok": True, "kind": kind,
            "provides": str(claim.get("provides", "")),
            "requires": [str(x) for x in claim.get("requires", [])],
            "iface_ok": True,
            # Merged contributions already passed the gate. Status recomputes
            # requires/provides from the claim; it does not re-run the prover.
            "check_ok": kind == "plan",
            "verify_ok": kind in ("fill", "composition"),
            "report_ignored": True,
        })
    return core({"op": "djinn_manifests", "roots": roots, "base_files": files, "claims": claims})


def gate_request(pr: int, main_files: list[str], roots: list[str], changes: list[dict],
                 mergeable: bool, built: bool | None = None, observation: dict | None = None) -> dict:
    req = {
        "op": "djinn_gate", "pr": pr, "changes": changes, "base_files": main_files,
        "roots": roots, "mergeable": mergeable,
    }
    if built is not None:
        req["built"] = built
    if observation is not None:
        req["observation"] = observation
    return req
