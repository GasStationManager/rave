"""The Djinn backend: observations for the core, and the checks it asks for.

The shell re-runs `cargo check` for a plan and `cargo djinn verify` for a
fill or a composition. It never treats a contributor's `djinn/report.toml`
as evidence. Decisions stay in `RaveCore.Djinn`.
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


def fill_solution(tree: Path, fid: int) -> str:
    root = tree / "Contrib" / f"P{fid}"
    for cand in (root / "djinn" / "solution" / "mod.rs", root / "src" / "lib.rs",
                 root / "fill.rs", root / "solution.rs"):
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
    except ShellError as e:
        return False, str(e)
    args = [*cmd, "verify"]
    if backend == "verus":
        args += ["--backend", "verus"]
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
        rc, log = run_bounded(args, crate, timeout)
    finally:
        if saved is not None:
            home_cfg.write_text(saved)
        if clean is not None:
            shutil.rmtree(clean.parent, ignore_errors=True)
    text = log if isinstance(log, str) else log.decode(errors="replace")
    # `cargo djinn verify` exits 0 only on PASS. A leftover report is ignored.
    return rc == 0, text


def assemble(tree: Path, dest: Path, provides: str, plan_pr: int, fills: dict[str, int],
             composition_pr: int) -> Path:
    """Build a Djinn crate: child solutions, the plan, the parent spec, and
    the composition contribution's proofs."""
    dest.mkdir(parents=True, exist_ok=True)
    (dest / "src").mkdir(exist_ok=True)
    (dest / "djinn" / "solution").mkdir(parents=True, exist_ok=True)
    parts = [fill_solution(tree, fid) for fid in fills.values()]
    parts.append(plan_source(tree, plan_pr))
    (dest / "djinn" / "solution" / "mod.rs").write_text("\n\n".join(parts) + "\n")
    (dest / "src" / "lib.rs").write_text("pub mod spec;\ndjinn::solution!();\n")
    (dest / "src" / "spec.rs").write_text(spec_text(tree, provides))
    src = tree / "Contrib" / f"P{composition_pr}"
    cargo = src / "Cargo.toml"
    if cargo.is_file():
        (dest / "Cargo.toml").write_text(cargo.read_text())
    else:
        ns = "".join(p.capitalize() for p in fn_name_of_iface(provides).split("_")) or "RaveLink"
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

    if kind == "plan":
        work = Path(tempfile.mkdtemp(prefix="rave-djinn-plan-"))
        try:
            write_plan_crate(tree, work, provides, requires, plan_source(tree, pr))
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
            if not specs_match(spec_text(tree, provides), crate_spec(crate)):
                obs["verify_ok"] = False
            else:
                ok, _ = run_verify(crate, proof_backend(cfg), timeout)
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
            assemble(tree, work, provides, plan_pr, fills, pr)
            if djinn_cmd() is None:
                obs["verify_ok"] = False
            else:
                ok, _ = run_verify(work, proof_backend(cfg), timeout)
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
