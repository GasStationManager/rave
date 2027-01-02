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

from .shell import ShellError, TIMED_OUT, core, run_bounded, run_confined


class ToolError(ShellError):
    """The gate could not run a check. This is not a refusal of the contribution."""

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
#: Djinn's Lean, from the Aeneas bundle this backend was checked with.
DJINN_LEAN = "4.35.0"
AENEAS_VERSION = "16f463e6"
DJINN_CRATE_VERSION = "0.1.0"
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
    refuse_hooks(crate)
    rc, log = run_tool([cargo(), "check", "--offline", "--quiet"], crate, timeout)
    return rc == 0, log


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
    """The `djinn` crate the gate links fills against.

    The location comes from the environment, or from the installed
    `cargo-djinn` binary. A path the gate was not told about is not used.
    """
    for key in ("RAVE_DJINN_LIB", "DJINN_LIB"):
        env = os.environ.get(key)
        if env and (Path(env) / "Cargo.toml").is_file():
            return Path(env).resolve()
    cmd = shutil.which("cargo-djinn") or os.environ.get("RAVE_DJINN")
    if not cmd:
        return None
    here = Path(cmd).resolve()
    for parent in here.parents:
        manifest = parent / "Cargo.toml"
        if not manifest.is_file():
            continue
        try:
            name = tomllib.loads(manifest.read_text()).get("package", {}).get("name")
        except (OSError, tomllib.TOMLDecodeError):
            continue
        if name == "djinn":
            return parent
    return None


NS = re.compile(r"[A-Za-z][A-Za-z0-9_]*")


def contributor_namespace(crate: Path, fallback: str) -> str:
    """The one manifest key a contribution may choose: the proof namespace.

    Every other key is written by the gate. A namespace that is not a plain
    identifier is ignored.
    """
    manifest = crate / "Cargo.toml"
    if not manifest.is_file():
        return fallback
    try:
        data = tomllib.loads(manifest.read_text())
    except (OSError, tomllib.TOMLDecodeError):
        return fallback
    ns = (((data.get("package") or {}).get("metadata") or {}).get("djinn") or {}).get("namespace")
    if isinstance(ns, str) and NS.fullmatch(ns):
        return ns
    return fallback


def refuse_hooks(crate: Path) -> None:
    """Cargo runs `build.rs` and reads `.cargo/` even when the manifest is the gate's."""
    if (crate / "build.rs").exists():
        raise ShellError("a contribution may not ship build.rs")
    if (crate / ".cargo").exists():
        raise ShellError("a contribution may not ship .cargo/")


def refuse_extra_dependencies(crate: Path) -> None:
    """A contribution may name `djinn` and `vstd`. The gate writes both."""
    manifest = crate / "Cargo.toml"
    if not manifest.is_file():
        return
    try:
        data = tomllib.loads(manifest.read_text())
    except (OSError, tomllib.TOMLDecodeError) as e:
        raise ShellError(f"{manifest} is not valid TOML: {e}") from e
    for section in ("dev-dependencies", "build-dependencies", "target"):
        if data.get(section):
            raise ShellError(f"a contribution may not ship [{section}]")
    extra = sorted(set(data.get("dependencies") or {}) - {"djinn", "vstd"})
    if extra:
        raise ShellError("a contribution may not depend on " + ", ".join(extra))


def write_gate_manifest(crate: Path, backend: str, namespace: str) -> None:
    """Write the crate configuration. Contributor paths and tool names are not kept."""
    lib = djinn_lib()
    if lib is None:
        raise ToolError("the djinn crate is not installed; set RAVE_DJINN_LIB")
    if not NS.fullmatch(namespace):
        raise ShellError(f"bad proof namespace {namespace}")
    lines = [
        "[package]",
        'name = "rave_djinn"',
        'version = "0.1.0"',
        'edition = "2021"',
        "",
        "[dependencies]",
        f'djinn = {{ path = "{lib}" }}',
    ]
    if backend == "verus":
        lines.append(f'vstd = "{VSTD_PIN}"')
    lines += ["", "[package.metadata.djinn]", 'spec = "src/spec.rs"', f'namespace = "{namespace}"']
    if backend == "verus":
        binary = verus_bin()
        if binary is None:
            raise ToolError("Verus is not installed; set RAVE_VERUS or DJINN_VERUS")
        if not verus_release_ok(binary):
            raise ToolError(f"Verus at {binary} is not release {VERUS_RELEASE}")
        lines += ['backend = "verus"', f'verus = "{binary}"']
    else:
        lines += ["", "[package.metadata.charon]", 'preset = "aeneas"']
        for key, env in (("charon", "DJINN_CHARON"), ("aeneas", "DJINN_AENEAS"),
                         ("aeneas_lean", "DJINN_AENEAS_LEAN")):
            value = os.environ.get(env)
            if value:
                lines.append(f'{key} = "{value}"')
    (crate / "Cargo.toml").write_text("\n".join(lines) + "\n")


def prepare_crate(crate: Path, backend: str, namespace: str | None = None) -> None:
    """Refuse build hooks and replace the contributor manifest with the gate's."""
    refuse_hooks(crate)
    refuse_extra_dependencies(crate)
    ns = namespace or contributor_namespace(crate, "RaveFill")
    write_gate_manifest(crate, backend, ns)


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
    for cand in cands:
        if cand and Path(cand).is_file():
            return cand
    return None


def djinn_lean_bin() -> str:
    """The Lean Djinn's proof project runs: the one named by the Aeneas bundle."""
    backend = os.environ.get("DJINN_AENEAS_LEAN")
    if not backend:
        raise ToolError("DJINN_AENEAS_LEAN is not set; the gate cannot find Djinn's Lean")
    toolchain = Path(backend) / "lean-toolchain"
    if not toolchain.is_file():
        raise ToolError(f"{toolchain} is missing")
    text = toolchain.read_text().strip()
    version = text.split(":v", 1)[1] if ":v" in text else text.lstrip("v")
    elan = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")
    lean = elan / "toolchains" / f"leanprover--lean4---v{version}" / "bin" / "lean"
    if not lean.is_file():
        raise ToolError(f"Lean {version} from the Aeneas bundle is not installed")
    return str(lean)


def verus_release_ok(binary: str) -> bool:
    rc, log = run_bounded([binary, "--version"], Path(binary).resolve().parent, 30)
    text = log if isinstance(log, str) else log.decode(errors="replace")
    versions = [line.split(":", 1)[1].strip() for line in text.splitlines() if line.strip().startswith("Version:")]
    return rc == 0 and versions == [VERUS_RELEASE]


def _version_line(cmd: list[str]) -> str:
    rc, log = run_bounded(cmd, Path("/"), 30)
    text = log if isinstance(log, str) else log.decode(errors="replace")
    if rc != 0:
        raise ToolError(f"{' '.join(cmd)} failed: {text[-500:]}")
    return text.strip()


def tool_versions(backend: str, cfg: dict | None = None) -> dict:
    """Exact versions of the tools that will judge a contribution.

    A pin is an equality, not a substring. The project may override the
    defaults in `[djinn]` of `rave.toml`.
    """
    pins = dict((cfg or {}).get("djinn") or {})
    want_lean = str(pins.get("lean") or DJINN_LEAN)
    want_aeneas = str(pins.get("aeneas") or AENEAS_VERSION)
    want_djinn = str(pins.get("djinn") or DJINN_CRATE_VERSION)
    want_verus = str(pins.get("verus") or VERUS_RELEASE)
    lib = djinn_lib()
    if lib is None:
        raise ToolError("the djinn crate is not installed; set RAVE_DJINN_LIB")
    try:
        crate_ver = tomllib.loads((lib / "Cargo.toml").read_text()).get("package", {}).get("version")
    except (OSError, tomllib.TOMLDecodeError) as e:
        raise ToolError(f"the djinn crate manifest cannot be read: {e}") from e
    if crate_ver != want_djinn:
        raise ToolError(f"djinn crate version {crate_ver} is not {want_djinn}")
    cmd = djinn_cmd()
    if cmd is None:
        raise ToolError("cargo-djinn is not installed")
    binary = shutil.which(cmd[0]) if cmd[0] != "cargo" else shutil.which("cargo-djinn")
    digest = ""
    if binary and Path(binary).is_file():
        import hashlib
        digest = hashlib.sha256(Path(binary).resolve().read_bytes()).hexdigest()
    found = {"djinn": crate_ver, "cargo_djinn_sha256": digest}
    if backend == "verus":
        verus = verus_bin()
        if verus is None:
            raise ToolError("Verus is not installed; set RAVE_VERUS or DJINN_VERUS")
        # The vstd pin belongs to this Verus release. A project cannot name another.
        if want_verus != VERUS_RELEASE or not verus_release_ok(verus):
            raise ToolError(f"Verus is not release {VERUS_RELEASE}")
        found["verus"] = VERUS_RELEASE
        return found
    lean_bin = djinn_lean_bin()
    lean_text = _version_line([lean_bin, "--version"])
    # `Lean (version 4.35.0, ...)`: the version token must be equal, not a prefix.
    m = re.search(r"version ([0-9][^,)]*)", lean_text)
    got_lean = m.group(1) if m else ""
    if got_lean != want_lean:
        raise ToolError(f"Lean {got_lean or lean_text} is not {want_lean}")
    aeneas = os.environ.get("DJINN_AENEAS") or shutil.which("aeneas")
    if not aeneas:
        raise ToolError("Aeneas is not installed; set DJINN_AENEAS")
    aeneas_text = _version_line([aeneas, "-version"])
    got_aeneas = aeneas_text.split()[-1] if aeneas_text else ""
    if got_aeneas != want_aeneas:
        raise ToolError(f"Aeneas {got_aeneas or aeneas_text} is not {want_aeneas}")
    found.update(lean=got_lean, aeneas=got_aeneas)
    return found


def _tool_reads() -> list[Path]:
    """Directories a confined Djinn command may read. The crate itself is writable."""
    found: list[Path] = []

    def add(path: Path | str | None) -> None:
        if not path:
            return
        p = Path(path)
        if p.exists():
            found.append(p.resolve() if p.is_dir() else p.resolve().parent)

    add(djinn_lib())
    add(os.environ.get("RUSTUP_HOME") or "/usr/local/rustup")
    # Not the Cargo home itself: that directory can hold credentials.toml.
    for cargo_home in (os.environ.get("CARGO_HOME") or "/usr/local/cargo", Path.home() / ".cargo"):
        home = Path(cargo_home)
        for name in ("registry", "git", "bin"):
            add(home / name)
    add(os.environ.get("ELAN_HOME") or Path.home() / ".elan")
    # Only the caches Djinn reads. The rest of ~/.cache stays out of the sandbox.
    add(os.environ.get("MATHLIB_CACHE_DIR") or Path.home() / ".cache" / "mathlib")
    add(os.environ.get("DJINN_LAKE_PACKAGES") or Path.home() / ".cache" / "djinn" / "lake-packages")
    for key in ("DJINN_AENEAS", "DJINN_CHARON", "DJINN_AENEAS_LEAN", "RAVE_DJINN", "RAVE_VERUS", "DJINN_VERUS"):
        add(os.environ.get(key))
    add(shutil.which("cargo-djinn"))
    add(shutil.which("cargo"))
    add(verus_bin())
    # The directory that holds the binary, not its parent: a Verus install
    # under the home directory must not make the home directory readable.
    for cmd in (shutil.which("cargo-djinn"), shutil.which("verus"), verus_bin()):
        if cmd and Path(cmd).exists():
            add(Path(cmd).resolve().parent)
    kept = []
    for d in found:
        if d not in kept and d != Path("/"):
            kept.append(d)
    return kept


def _clean_home() -> Path:
    """A home directory whose git config has no remote rewrites.

    Djinn's Lean sandbox reads `$HOME/.gitconfig`. The gate does not edit the
    real one.
    """
    home = Path(tempfile.mkdtemp(prefix="rave-djinn-home-"))
    (home / ".gitconfig").write_text("[user]\n\tname = rave-gate\n\temail = rave-gate@example.invalid\n")
    return home


def run_tool(cmd: list[str], cwd: Path, timeout: float, env: dict | None = None) -> tuple[int, str]:
    """Run a Djinn or Cargo command confined: no network, crate writable, tools read-only."""
    if shutil.which("bwrap") is None:
        raise ToolError("bubblewrap is not installed; Djinn checks are not run unconfined")
    home = _clean_home()
    child = {
        "HOME": str(home),
        "GIT_CONFIG_GLOBAL": str(home / ".gitconfig"),
        "CARGO_HOME": os.environ.get("CARGO_HOME") or str(Path.home() / ".cargo"),
        "RUSTUP_HOME": os.environ.get("RUSTUP_HOME") or str(Path.home() / ".rustup"),
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        # The sandbox has no network. Crates must already be in the registry cache.
        "CARGO_NET_OFFLINE": "true",
        "XDG_CACHE_HOME": str(Path.home() / ".cache"),
        # Mathlib's cache defaults to `$HOME/.cache/mathlib`, and HOME here is temporary.
        "MATHLIB_CACHE_DIR": str(Path.home() / ".cache" / "mathlib"),
    }
    lake_pkgs = os.environ.get("DJINN_LAKE_PACKAGES") or str(Path.home() / ".cache" / "djinn" / "lake-packages")
    if Path(lake_pkgs).exists():
        child["DJINN_LAKE_PACKAGES"] = lake_pkgs
    for key in ("DJINN_AENEAS", "DJINN_CHARON", "DJINN_AENEAS_LEAN"):
        if os.environ.get(key):
            child[key] = os.environ[key]
    child["ELAN_HOME"] = os.environ.get("ELAN_HOME") or str(Path.home() / ".elan")
    if env:
        child.update(env)
    try:
        rc, log = run_confined(cmd, cwd, timeout, writable=[cwd, home],
                               readable=_tool_reads(), env=child)
    finally:
        shutil.rmtree(home, ignore_errors=True)
    if rc == TIMED_OUT:
        raise ToolError(f"{' '.join(cmd)} timed out")
    text = log if isinstance(log, str) else log.decode(errors="replace")
    return rc, text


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
    # `src/lib.rs` is the gate's stub. The solution is the file Djinn reads.
    cands.extend((root / "djinn" / "solution" / "mod.rs",
                  root / "fill.rs", root / "solution.rs"))
    for cand in cands:
        if cand.is_file():
            return cand.read_text()
    raise ShellError(f"fill P{fid} has no Rust solution")


def child_solution(tree: Path, cid: int, backend: str = "lean",
                   seen: set[int] | None = None) -> str:
    """The Rust that solves a child: a fill's solution, or a composition's assembled crate."""
    seen = set() if seen is None else seen
    if cid in seen:
        raise ShellError(f"composition P{cid} names itself")
    seen.add(cid)
    claim = read_claim(tree, cid)
    if claim and claim.get("kind") == "composition":
        plan_pr = int(claim.get("plan", 0))
        fills = {str(k): int(v) for k, v in (claim.get("fills") or {}).items()}
        requires = [str(x) for x in claim.get("requires", [])]
        if plan_pr == cid or cid in fills.values():
            raise ShellError(f"composition P{cid} names itself")
        work = Path(tempfile.mkdtemp(prefix="rave-djinn-child-"))
        try:
            assemble(tree, work, str(claim.get("provides", "")), plan_pr, fills, cid, backend, requires, seen)
            rel = Path("djinn") / ("verus" if backend == "verus" else "") / "solution" / "mod.rs"
            if backend == "verus":
                rel = Path("djinn") / "verus" / "solution" / "mod.rs"
            else:
                rel = Path("djinn") / "solution" / "mod.rs"
            path = work / rel
            if not path.is_file():
                raise ShellError(f"composition P{cid} assembled no solution")
            return path.read_text()
        finally:
            shutil.rmtree(work, ignore_errors=True)
    return fill_solution(tree, cid, backend)


def run_verify(crate: Path, backend: str, timeout: float) -> tuple[bool, str]:
    """Re-run Djinn's verifier. A shipped report is ignored."""
    ignore_reports(crate)
    cmd = djinn_cmd()
    if cmd is None:
        raise ToolError("cargo-djinn is not installed; the gate cannot re-run verification")
    prepare_crate(crate, backend)
    args = [*cmd, "verify"]
    env = None
    if backend == "verus":
        args += ["--backend", "verus"]
        binary = verus_bin()
        if binary is None:
            raise ToolError("Verus is not installed; set RAVE_VERUS or DJINN_VERUS")
        env = {"DJINN_VERUS": binary, "RAVE_VERUS": binary}
    rc, text = run_tool(args, crate, timeout, env=env)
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


def _copy_proofs(src: Path, dest: Path, backend: str) -> None:
    if backend == "verus":
        proofs = src / "djinn" / "verus" / "src" / "proofs.rs"
        if proofs.is_file():
            (dest / "djinn" / "verus" / "src").mkdir(parents=True, exist_ok=True)
            shutil.copy2(proofs, dest / "djinn" / "verus" / "src" / "proofs.rs")
        helpers = src / "djinn" / "verus" / "src" / "proofs"
        if helpers.is_dir():
            shutil.copytree(helpers, dest / "djinn" / "verus" / "src" / "proofs", dirs_exist_ok=True)
        return
    proofs = src / "djinn" / "proofs"
    if proofs.is_dir():
        shutil.copytree(proofs, dest / "djinn" / "proofs", dirs_exist_ok=True)


def assemble_fill(tree: Path, dest: Path, pr: int, provides: str, backend: str) -> Path:
    """A fresh crate for one fill. Only the solution and the proofs are copied."""
    src = fill_crate_dir(tree, pr)
    refuse_hooks(src)
    refuse_extra_dependencies(src)
    dest.mkdir(parents=True, exist_ok=True)
    (dest / "src").mkdir(exist_ok=True)
    solution = fill_solution(tree, pr, backend)
    (dest / "src" / "lib.rs").write_text("pub mod spec;\ndjinn::solution!();\n")
    (dest / "src" / "spec.rs").write_text(spec_text(tree, provides))
    ns = contributor_namespace(src, "RaveFill")
    if backend == "verus":
        (dest / "djinn" / "verus" / "solution").mkdir(parents=True, exist_ok=True)
        (dest / "djinn" / "verus" / "solution" / "mod.rs").write_text(solution)
    else:
        (dest / "djinn" / "solution").mkdir(parents=True, exist_ok=True)
        (dest / "djinn" / "solution" / "mod.rs").write_text(solution)
    write_gate_manifest(dest, backend, ns)
    _copy_proofs(src, dest, backend)
    return dest


def assemble(tree: Path, dest: Path, provides: str, plan_pr: int, fills: dict[str, int],
             composition_pr: int, backend: str = "lean",
             requires: list[str] | None = None, seen: set[int] | None = None) -> Path:
    """Build a Djinn crate: child solutions, the plan, the parent spec, and
    the composition contribution's proofs."""
    dest.mkdir(parents=True, exist_ok=True)
    (dest / "src").mkdir(exist_ok=True)
    parts = [child_solution(tree, fid, backend, seen) for fid in fills.values()]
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
    fallback = "".join(p.capitalize() for p in fn_name_of_iface(provides).split("_")) or "RaveLink"
    ns = contributor_namespace(src, fallback)
    if backend == "verus":
        (dest / "djinn" / "verus" / "solution").mkdir(parents=True, exist_ok=True)
        (dest / "djinn" / "verus" / "solution" / "mod.rs").write_text("\n\n".join(parts) + "\n")
        kids = requires if requires is not None else list(fills)
        (dest / "src" / "spec.rs").write_text(merged_spec(tree, provides, kids))
        write_gate_manifest(dest, backend, ns)
        _copy_proofs(src, dest, backend)
        return dest
    (dest / "djinn" / "solution").mkdir(parents=True, exist_ok=True)
    (dest / "djinn" / "solution" / "mod.rs").write_text("\n\n".join(parts) + "\n")
    (dest / "src" / "spec.rs").write_text(spec_text(tree, provides))
    write_gate_manifest(dest, backend, ns)
    _copy_proofs(src, dest, backend)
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
        raise ToolError("pinned Verus is not installed")
    cmd = djinn_cmd()
    if cmd is None:
        raise ToolError("cargo-djinn is not installed")
    work = Path(tempfile.mkdtemp(prefix="rave-verus-plan-"))
    try:
        (work / "src").mkdir()
        (work / "djinn" / "verus" / "solution").mkdir(parents=True)
        lib = djinn_lib()
        if lib is None:
            raise ToolError("the djinn crate is not installed; set RAVE_DJINN_LIB")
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
        rc, log = run_tool([*cmd, "translate", "--backend", "verus"], work, timeout,
                           env={"DJINN_VERUS": binary})
        if rc != 0:
            return False, log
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
        rc, text = run_tool(
            [binary, "--crate-type=lib", "src/lib.rs", "--edition=2021",
             "--crate-name", "rave_verus_plan", "--multiple-errors", "4",
             "--triggers-mode", "silent"],
            vdir, timeout,
        )
        ok = rc == 0 and "0 errors" in text
        return ok, text
    except ToolError:
        raise
    except ShellError as e:
        return False, str(e)
    finally:
        shutil.rmtree(work, ignore_errors=True)


def translate_interface(tree: Path, rel: str, backend: str, timeout: float) -> bool:
    """Lower one interface with Djinn. A declaration that cannot be lowered is refused."""
    cmd = djinn_cmd()
    if cmd is None:
        raise ToolError("cargo-djinn is not installed; the gate cannot translate an interface")
    work = Path(tempfile.mkdtemp(prefix="rave-djinn-iface-"))
    try:
        (work / "src").mkdir()
        text = (tree / rel).read_text()
        (work / "src" / "spec.rs").write_text(text)
        (work / "src" / "lib.rs").write_text("pub mod spec;\n")
        ns = "RaveIface"
        write_gate_manifest(work, backend, ns)
        args = [*cmd, "translate"]
        env = None
        if backend == "verus":
            args += ["--backend", "verus"]
            binary = verus_bin()
            if binary is None:
                raise ToolError("Verus is not installed; set RAVE_VERUS or DJINN_VERUS")
            env = {"DJINN_VERUS": binary, "RAVE_VERUS": binary}
        rc, _ = run_tool(args, work, timeout, env=env)
        return rc == 0
    finally:
        shutil.rmtree(work, ignore_errors=True)


def plan_is_pending(tree: Path, plan_pr: int, ignore_pr: int = 0) -> bool:
    """A merged plan stays pending until a retirement on main names it."""
    claim = read_claim(tree, plan_pr)
    if not claim or claim.get("kind") != "plan":
        return False
    contrib = tree / "Contrib"
    if not contrib.is_dir():
        return True
    for path in contrib.glob("P*/claim.toml"):
        other_pr = int(path.parent.name[1:])
        if other_pr == ignore_pr:
            continue
        other = read_claim(tree, other_pr)
        if not other or other.get("kind") != "retire":
            continue
        try:
            if int(other.get("retires", 0)) == plan_pr:
                return False
        except (TypeError, ValueError):
            continue
    return True


def observe_pr(tree: Path, pr: int, changes: list[dict], cfg: dict, timeout: float,
               author: str | None = None, author_of=None) -> dict:
    """Run the checks this pull request needs and return an observation."""
    backend = proof_backend(cfg)
    paths = [c["path"] for c in changes]
    iface_files = [p for p in paths if p.startswith("Iface/") and p.endswith(".rs")]
    contrib = any(p.startswith(f"Contrib/P{pr}/") for p in paths)
    claim = read_claim(tree, pr) if contrib else None
    kind = str((claim or {}).get("kind", ""))
    # Retirement runs no tool. Everything else that the gate judges needs them.
    tools = {} if kind == "retire" and not iface_files else tool_versions(backend, cfg)
    iface_ok = True
    for p in iface_files:
        text = (tree / p).read_text()
        name = p.rsplit("/", 1)[-1][:-3]
        fns = parse_fns(text)
        if not any(f["name"] == name for f in fns) and "djinn!" not in text:
            iface_ok = False
        if "djinn!" not in text and not fns:
            iface_ok = False
        elif not translate_interface(tree, p, backend, timeout):
            iface_ok = False

    if not contrib:
        return {
            "claim_ok": True, "kind": "interface", "provides": "", "requires": [],
            "iface_ok": iface_ok, "check_ok": True, "verify_ok": True, "report_ignored": True,
            "tools": tools,
        }

    if claim is None:
        return {
            "claim_ok": False, "kind": "", "provides": "", "requires": [],
            "iface_ok": iface_ok, "check_ok": False, "verify_ok": False, "report_ignored": True,
        }
    provides = str(claim.get("provides", ""))
    requires = [str(x) for x in claim.get("requires", [])]
    obs = {
        "claim_ok": True, "kind": kind, "provides": provides, "requires": requires,
        "iface_ok": iface_ok, "check_ok": False, "verify_ok": False, "report_ignored": True,
        "tools": tools, "log": "",
    }
    ignore_reports(tree / "Contrib" / f"P{pr}")

    if kind == "plan":
        work = Path(tempfile.mkdtemp(prefix="rave-djinn-plan-"))
        log = ""
        try:
            src = plan_source(tree, pr)
            if backend == "verus":
                write_verus_plan_crate(tree, work, provides, requires, src)
                ok, log = cargo_check(work, timeout)
                if ok:
                    ok, log = verus_modular_plan(tree, provides, requires, src, timeout)
                obs["check_ok"] = ok
            else:
                write_plan_crate(tree, work, provides, requires, src)
                ok, log = cargo_check(work, timeout)
                obs["check_ok"] = ok
        except ToolError:
            raise
        except ShellError as e:
            obs["check_ok"] = False
            log = str(e)
        finally:
            shutil.rmtree(work, ignore_errors=True)
        obs["log"] = log
        # Optional: Charon/Aeneas on the stubbed plan, when the tools are there.
        obs["translated"] = try_translate(work if work.exists() else tree)
    elif kind == "fill":
        work = Path(tempfile.mkdtemp(prefix="rave-djinn-fill-"))
        try:
            if backend == "verus":
                hit = audit_verus_tree(tree / "Contrib" / f"P{pr}")
                if hit:
                    raise ShellError(f"Verus audit refused {hit}")
            assemble_fill(tree, work, pr, provides, backend)
            ok, log = run_verify(work, backend, timeout)
            obs["verify_ok"] = ok
            obs["log"] = log
        except ToolError:
            raise
        except ShellError as e:
            obs["verify_ok"] = False
            obs["log"] = str(e)
        finally:
            shutil.rmtree(work, ignore_errors=True)
    elif kind == "composition":
        work = Path(tempfile.mkdtemp(prefix="rave-djinn-comp-"))
        try:
            plan_pr = int(claim.get("plan", 0))
            fills = {str(k): int(v) for k, v in (claim.get("fills") or {}).items()}
            if plan_pr < 1 or set(fills) != set(requires):
                raise ShellError("a composition names the plan and one fill per child")
            if plan_pr == pr or pr in fills.values():
                raise ShellError("a composition cannot name its own pull request")
            plan_claim = read_claim(tree, plan_pr)
            if not plan_claim or plan_claim.get("kind") != "plan" or plan_claim.get("provides") != provides:
                raise ShellError("the named plan is not a merged plan for this interface")
            for iface, fid in fills.items():
                fill_claim = read_claim(tree, fid)
                kind_ok = fill_claim and fill_claim.get("kind") in ("fill", "composition")
                if not kind_ok or fill_claim.get("provides") != iface:
                    raise ShellError(f"P{fid} is not a merged solution of {iface}")
            refuse_hooks(tree / "Contrib" / f"P{pr}")
            refuse_extra_dependencies(tree / "Contrib" / f"P{pr}")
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
            ok, log = run_verify(work, backend, timeout)
            obs["verify_ok"] = ok
            obs["log"] = log
            obs["imports"] = [plan_pr, *fills.values()]
        except ToolError:
            raise
        except (ShellError, ValueError) as e:
            obs["verify_ok"] = False
            obs["log"] = str(e)
        finally:
            shutil.rmtree(work, ignore_errors=True)
    elif kind == "retire":
        try:
            plan_pr = int(claim.get("retires", 0))
        except (TypeError, ValueError):
            plan_pr = 0
        plan_claim = read_claim(tree, plan_pr) if plan_pr else None
        plan_author = author_of(plan_pr) if author_of and plan_pr else None
        own = bool(author) and plan_author == author
        if plan_claim and plan_is_pending(tree, plan_pr, pr) and own:
            obs["provides"] = str(plan_claim.get("provides", ""))
            obs["retires"] = plan_pr
            obs["imports"] = [plan_pr]
            obs["check_ok"] = True
        else:
            obs["check_ok"] = False
            obs["retires"] = plan_pr
            if plan_claim:
                obs["provides"] = str(plan_claim.get("provides", ""))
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
        imports = []
        provides = str(claim.get("provides", ""))
        retires = 0
        if kind == "composition":
            try:
                imports = [int(claim.get("plan", 0)),
                           *[int(v) for v in (claim.get("fills") or {}).values()]]
            except (TypeError, ValueError):
                imports = []
            imports = [n for n in imports if n > 0]
        if kind == "retire":
            try:
                retires = int(claim.get("retires", 0))
            except (TypeError, ValueError):
                retires = 0
            plan_claim = read_claim(tree, retires) if retires else None
            if plan_claim:
                provides = str(plan_claim.get("provides", ""))
            imports = [retires] if retires else []
        claims.append({
            "id": pr, "claim_ok": True, "kind": kind,
            "provides": provides,
            "requires": [str(x) for x in claim.get("requires", [])],
            "iface_ok": True,
            # Merged contributions already passed the gate. Status recomputes
            # requires/provides from the claim; it does not re-run the prover.
            "check_ok": kind in ("plan", "retire"),
            "verify_ok": kind in ("fill", "composition"),
            "report_ignored": True,
            "imports": imports,
            "retires": retires,
            "log": "",
        })
    return core({"op": "djinn_manifests", "roots": roots, "base_files": files, "claims": claims})


def link_selection(contributions: list[dict], bindings: list[dict]) -> list[list] | None:
    """Bind each child to the fill the composition was verified with.

    The default link takes the lowest-numbered witness. A later fill of the
    same child may be the one the composition named.
    """
    if not bindings:
        return None
    root = bindings[-1]
    by_id = {int(c["id"]): c for c in contributions}
    comp = by_id.get(int(root["contrib"]))
    if not comp or not comp.get("imports"):
        return None
    chosen = {b["iface"]: int(b["contrib"]) for b in bindings}
    seen: set[int] = set()

    def take(node: dict | None) -> None:
        if not node or int(node["id"]) in seen:
            return
        seen.add(int(node["id"]))
        for iid in node.get("imports") or []:
            child = by_id.get(int(iid))
            # The plan provides the same interface as the composition. Keep the
            # composition as that interface's binding and take the child solutions.
            if child and child.get("provides") and child.get("provides") != node.get("provides"):
                chosen[child["provides"]] = int(iid)
            if child and child.get("imports"):
                take(child)

    take(comp)
    return [[iface, cid] for iface, cid in chosen.items()]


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
