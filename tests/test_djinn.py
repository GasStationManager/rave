"""The Djinn backend: path rules, deferred composition, and the example plan."""

from __future__ import annotations

import json
import os
import shutil
import tempfile
import unittest
from pathlib import Path

from support import make_project, offer
from rave import djinn, shell
from rave.bot import Bot
from rave.shell import Hub

ROOT = Path(__file__).resolve().parent.parent
EXAMPLE = ROOT / "examples" / "djinn" / "distinct-sum"

DEDUP = '''use djinn::djinn;
djinn! {
    pub fn dedup(v: &[u32]) -> r: Vec<u32> {
        r.len() <= v.len();
    }
}
'''

SUM = '''use djinn::djinn;
djinn! {
    pub fn sum(v: &[u32]) -> r: u64 {
        r == v.iter().map(|x| *x as u64).sum();
    }
}
'''

PLAN = (EXAMPLE / "plan.rs").read_text()


def djinn_project(dir: Path) -> tuple[Hub, Bot]:
    src = dir / "src"
    src.mkdir()
    (src / "rave.toml").write_text((EXAMPLE / "rave.toml").read_text())
    (src / "Spec").mkdir()
    (src / "Spec" / "distinct_sum.rs").write_text((EXAMPLE / "Spec" / "distinct_sum.rs").read_text())
    return make_project(dir / "hosted", source=src)


class SpecParse(unittest.TestCase):
    def test_root_signature(self):
        fns = djinn.parse_fns((EXAMPLE / "Spec" / "distinct_sum.rs").read_text())
        names = [f["name"] for f in fns]
        self.assertIn("distinct_sum", names)
        sig = next(f for f in fns if f["name"] == "distinct_sum")
        self.assertIn("distinct_sum", sig["rust"])
        self.assertIn("u64", sig["rust"])

    def test_stub_uses_unimplemented(self):
        stub = djinn.stub_fn({"rust": "pub fn dedup(v: &[u32]) -> Vec<u32>", "name": "dedup"})
        self.assertIn("unimplemented!", stub)
        self.assertIn("pub fn dedup", stub)

    def test_default_lean_gate_unchanged(self):
        c = shell.core({"op": "config", "config": {}})
        self.assertEqual(c["import_roots"], ["Init", "Std"])
        self.assertNotIn("Lean.Elab.PartialFixpoint.eqnInfoExt", c["extensions"])
        self.assertNotIn("rust_loop", c["extensions"])

    def test_aeneas_profile_is_opt_in(self):
        plain = djinn.apply_profile({"backend": "lean", "gate": {}})
        self.assertEqual(plain.get("gate"), {})
        widened = djinn.apply_profile({"backend": "lean", "gate": {"profile": "aeneas"}})
        self.assertIn("Aeneas", widened["gate"]["import_roots"])
        self.assertIn("Lean.Elab.PartialFixpoint.eqnInfoExt", widened["gate"]["extra_extensions"])
        # Defaults of a project that did not ask are not rewritten in the core.
        c = shell.core({"op": "config", "config": {}})
        self.assertEqual(c["axioms"], ["propext", "Classical.choice", "Quot.sound"])


class PendingComposition(unittest.TestCase):
    def test_pending_plan_does_not_solve(self):
        fill = {"id": 2, "provides": "A", "requires": [], "imports": [], "verified": False,
                "composition": "proved"}
        plan = {"id": 1, "provides": "R", "requires": ["A"], "imports": [], "verified": False,
                "composition": "pending"}
        s = shell.core({"op": "status", "roots": ["R"], "contributions": [plan, fill]})
        self.assertEqual(s["solved_roots"], [])
        self.assertIn(1, s["composition_pending"])
        proved = {**plan, "id": 3, "composition": "proved"}
        s2 = shell.core({"op": "status", "roots": ["R"], "contributions": [plan, fill, proved]})
        self.assertEqual(s2["solved_roots"], ["R"])

    def test_lean_contribution_defaults_to_proved(self):
        c = {"id": 1, "provides": "R", "requires": [], "imports": [], "verified": False}
        s = shell.core({"op": "status", "roots": ["R"], "contributions": [c]})
        self.assertEqual(s["solved_roots"], ["R"])
        self.assertEqual(s.get("composition_pending"), [])


class GatePaths(unittest.TestCase):
    def test_lean_path_still_refuses_rust(self):
        r = shell.core({"op": "gate", "pr": 1, "changes": [
            {"path": "Contrib/P1/claim.toml", "status": "A", "mode": "100644"}],
            "base_files": ["rave.toml"], "roots": ["Spec.Pos"], "config": {},
            "mergeable": True})
        self.assertEqual(r["decision"], "refuse")
        self.assertEqual(r["code"], "path_not_allowed")

    def test_djinn_scope_asks_to_build(self):
        r = shell.core(djinn.gate_request(
            1, ["rave.toml", "Spec/distinct_sum.rs"], ["Spec.distinct_sum"],
            [{"path": "Iface/P1/dedup.rs", "status": "A", "mode": "100644"}], True))
        self.assertEqual(r["decision"], "need_build")

    def test_report_is_not_evidence(self):
        r = shell.core(djinn.gate_request(
            1, ["rave.toml", "Spec.distinct_sum.rs"], ["Spec.distinct_sum"],
            [{"path": "Contrib/P1/claim.toml", "status": "A", "mode": "100644"}],
            True, built=True,
            observation={"claim_ok": True, "kind": "fill", "provides": "Spec.distinct_sum",
                         "requires": [], "iface_ok": True, "check_ok": True,
                         "verify_ok": True, "report_ignored": False}))
        self.assertEqual(r["decision"], "refuse")


class ExamplePlan(unittest.TestCase):
    def test_plan_checks_against_stubs_and_stays_pending(self):
        if not lean_djinn_ready():
            self.skipTest("cargo-djinn or Aeneas is not installed")
        with tempfile.TemporaryDirectory() as tmp:
            hub, bot = djinn_project(Path(tmp))
            n = bot.open_pr("alice")
            files = {
                f"Iface/P{n}/dedup.rs": DEDUP,
                f"Iface/P{n}/sum.rs": SUM,
                f"Contrib/P{n}/claim.toml": (
                    f'kind = "plan"\nprovides = "Spec.distinct_sum"\n'
                    f'requires = ["Iface.P{n}.dedup", "Iface.P{n}.sum"]\n'
                ),
                f"Contrib/P{n}/plan.rs": PLAN,
                # A fake PASS report must not help a fill; here it must not
                # change a plan's early check either.
                f"Contrib/P{n}/djinn/report.toml": "[run]\npass = true\n",
            }
            r = bot.submit(n, offer(hub, hub.rev("refs/heads/main"), files))
            self.assertEqual(r["decision"], "accept", r)
            s = bot.status()
            self.assertEqual(s["solved_roots"], [])
            self.assertIn("Iface.P{n}.dedup".format(n=n), s["open"])
            self.assertIn("Iface.P{n}.sum".format(n=n), s["open"])
            # Children are not filled, so composition is not yet pending.
            self.assertEqual(s.get("composition_pending"), [])

    def test_ill_typed_plan_is_refused(self):
        if not lean_djinn_ready():
            self.skipTest("cargo-djinn or Aeneas is not installed")
        with tempfile.TemporaryDirectory() as tmp:
            hub, bot = djinn_project(Path(tmp))
            n = bot.open_pr("mallory")
            files = {
                f"Iface/P{n}/dedup.rs": DEDUP,
                f"Iface/P{n}/sum.rs": SUM,
                f"Contrib/P{n}/claim.toml": (
                    f'kind = "plan"\nprovides = "Spec.distinct_sum"\n'
                    f'requires = ["Iface.P{n}.dedup", "Iface.P{n}.sum"]\n'
                ),
                f"Contrib/P{n}/plan.rs": "pub fn distinct_sum(v: &[u32]) -> u64 { dedup(v) }\n",
            }
            r = bot.submit(n, offer(hub, hub.rev("refs/heads/main"), files))
            self.assertEqual(r["decision"], "refuse", r)

    def test_fill_without_verify_is_refused(self):
        if not lean_djinn_ready():
            self.skipTest("cargo-djinn or Aeneas is not installed")
        with tempfile.TemporaryDirectory() as tmp:
            hub, bot = djinn_project(Path(tmp))
            n = bot.open_pr("bob")
            files = {
                f"Contrib/P{n}/claim.toml": 'kind = "fill"\nprovides = "Spec.distinct_sum"\nrequires = []\n',
                f"Contrib/P{n}/Cargo.toml": '[package]\nname = "x"\nversion = "0.1.0"\nedition = "2021"\n',
                f"Contrib/P{n}/src/lib.rs": "pub fn distinct_sum(v: &[u32]) -> u64 { 0 }\n",
                f"Contrib/P{n}/djinn/report.toml": "[run]\npass = true\n",
            }
            r = bot.submit(n, offer(hub, hub.rev("refs/heads/main"), files))
            self.assertEqual(r["decision"], "refuse", r)
            self.assertTrue(r["build"]["log_tail"], r)
            self.assertTrue(r["build"].get("errors"), r)


def tree_files(root: Path, prefix: str) -> dict[str, str]:
    out = {}
    for p in sorted(root.rglob("*")):
        if p.is_file():
            out[f"{prefix}/{p.relative_to(root).as_posix()}"] = p.read_text()
    return out


class DoubleEndToEnd(unittest.TestCase):
    """Plan, filled child, deferred composition, through the Djinn gate."""

    def test_plan_fill_and_composition_solve_the_root(self):
        example = ROOT / "examples" / "djinn" / "double"
        if djinn.djinn_cmd() is None or djinn.djinn_lib() is None:
            self.skipTest("cargo-djinn is not installed")
        if not os.environ.get("DJINN_AENEAS"):
            self.skipTest("Aeneas is not on the environment")
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "src"
            src.mkdir()
            (src / "rave.toml").write_text((example / "rave.toml").read_text())
            (src / "Spec").mkdir()
            (src / "Spec" / "double.rs").write_text((example / "Spec" / "double.rs").read_text())
            hub, bot = make_project(Path(tmp) / "hosted", source=src)

            plan_pr = bot.open_pr("alice")
            plan = bot.submit(plan_pr, offer(hub, hub.rev("refs/heads/main"), {
                f"Iface/P{plan_pr}/add.rs": (example / "add.rs").read_text(),
                f"Contrib/P{plan_pr}/claim.toml": (
                    f'kind = "plan"\nprovides = "Spec.double"\n'
                    f'requires = ["Iface.P{plan_pr}.add"]\n'
                ),
                f"Contrib/P{plan_pr}/plan.rs": (example / "plan.rs").read_text(),
            }))
            self.assertEqual(plan["decision"], "accept", plan)
            s = bot.status()
            self.assertEqual(s["solved_roots"], [])
            self.assertIn(f"Iface.P{plan_pr}.add", s["open"])

            fill_pr = bot.open_pr("bob")
            fill_files = tree_files(example / "fills" / "add", f"Contrib/P{fill_pr}")
            fill_files[f"Contrib/P{fill_pr}/claim.toml"] = (
                f'kind = "fill"\nprovides = "Iface.P{plan_pr}.add"\nrequires = []\n'
            )
            fill_files[f"Contrib/P{fill_pr}/djinn/report.toml"] = "[run]\npass = true\n"
            fill = bot.submit(fill_pr, offer(hub, hub.rev("refs/heads/main"), fill_files))
            self.assertEqual(fill["decision"], "accept", fill)
            s = bot.status()
            self.assertEqual(s["solved_roots"], [])
            self.assertIn(plan_pr, s["composition_pending"])

            bad = bot.open_pr("mallory")
            refused = bot.submit(bad, offer(hub, hub.rev("refs/heads/main"), {
                f"Contrib/P{bad}/claim.toml": (
                    f'kind = "composition"\nprovides = "Spec.double"\n'
                    f'requires = ["Iface.P{plan_pr}.add"]\n'
                    f'plan = {plan_pr}\n'
                    f'[fills]\n"Iface.P{plan_pr}.add" = {fill_pr}\n'
                ),
                f"Contrib/P{bad}/djinn/report.toml": "[run]\npass = true\n",
            }))
            self.assertEqual(refused["decision"], "refuse", refused)

            comp_pr = bot.open_pr("carol")
            comp_files = tree_files(example / "composition", f"Contrib/P{comp_pr}")
            comp_files[f"Contrib/P{comp_pr}/claim.toml"] = (
                f'kind = "composition"\nprovides = "Spec.double"\n'
                f'requires = ["Iface.P{plan_pr}.add"]\n'
                f'plan = {plan_pr}\n'
                f'[fills]\n"Iface.P{plan_pr}.add" = {fill_pr}\n'
            )
            comp = bot.submit(comp_pr, offer(hub, hub.rev("refs/heads/main"), comp_files))
            self.assertEqual(comp["decision"], "accept", comp)
            self.assertEqual(comp["build"]["log_tail"], "")
            self.assertNotIn("errors", comp["build"])
            s = bot.status()
            self.assertEqual(s["solved_roots"], ["Spec.double"])
            self.assertEqual(s.get("composition_pending"), [])
            linked = bot.link("Spec.double")
            self.assertTrue(linked["ok"], linked)
            bound = {b["iface"]: b["contrib"] for b in linked["bindings"]}
            self.assertEqual(bound.get(f"Iface.P{plan_pr}.add"), fill_pr)
            self.assertEqual(bound.get("Spec.double"), comp_pr)
            excised = bot.excise(fill_pr, "test")
            self.assertIn(comp_pr, excised["removed"])
            self.assertEqual(bot.status()["solved_roots"], [])


def verus_ready() -> bool:
    binary = djinn.verus_bin()
    return bool(binary and djinn.verus_release_ok(binary) and djinn.djinn_cmd())


class VerusAudit(unittest.TestCase):
    def test_escape_tokens_are_refused(self):
        for token in ("assume", "admit", "external_body", "assume_specification"):
            self.assertEqual(djinn.audit_verus_text(f"fn f() {{ {token}(false); }}"), token)
        self.assertIsNone(djinn.audit_verus_text("fn f<'static>() {}"))
        self.assertIsNone(djinn.audit_verus_text(
            (ROOT / "examples" / "djinn" / "double-verus" / "plan.rs").read_text()))


class VerusEndToEnd(unittest.TestCase):
    """Root, plan, verified child, and a solved root, on the Verus backend."""

    def test_plan_fill_and_composition_solve_the_root(self):
        example = ROOT / "examples" / "djinn" / "double-verus"
        if not verus_ready():
            self.skipTest("the pinned Verus release is not installed")
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "src"
            src.mkdir()
            (src / "rave.toml").write_text((example / "rave.toml").read_text())
            (src / "Spec").mkdir()
            (src / "Spec" / "double.rs").write_text((example / "Spec" / "double.rs").read_text())
            hub, bot = make_project(Path(tmp) / "hosted", source=src)

            plan_pr = bot.open_pr("alice")
            plan = bot.submit(plan_pr, offer(hub, hub.rev("refs/heads/main"), {
                f"Iface/P{plan_pr}/add.rs": (example / "add.rs").read_text(),
                f"Contrib/P{plan_pr}/claim.toml": (
                    f'kind = "plan"\nprovides = "Spec.double"\n'
                    f'requires = ["Iface.P{plan_pr}.add"]\n'
                ),
                f"Contrib/P{plan_pr}/plan.rs": (example / "plan.rs").read_text(),
            }))
            self.assertEqual(plan["decision"], "accept", plan)
            s = bot.status()
            self.assertEqual(s["solved_roots"], [])
            self.assertIn(f"Iface.P{plan_pr}.add", s["open"])

            wrong_plan = bot.open_pr("mallory")
            bad_plan = bot.submit(wrong_plan, offer(hub, hub.rev("refs/heads/main"), {
                f"Contrib/P{wrong_plan}/claim.toml": (
                    'kind = "plan"\nprovides = "Spec.double"\n'
                    f'requires = ["Iface.P{plan_pr}.add"]\n'
                ),
                f"Contrib/P{wrong_plan}/plan.rs": (example / "plan.rs").read_text().replace(
                    "crate::spec::add(x, x)", "crate::spec::add(x, 1)"),
            }))
            self.assertEqual(bad_plan["decision"], "refuse", bad_plan)

            fill_pr = bot.open_pr("bob")
            fill_files = tree_files(example / "fills" / "add", f"Contrib/P{fill_pr}")
            fill_files[f"Contrib/P{fill_pr}/claim.toml"] = (
                f'kind = "fill"\nprovides = "Iface.P{plan_pr}.add"\nrequires = []\n'
            )
            fill_files[f"Contrib/P{fill_pr}/djinn/verus/report.toml"] = "[run]\npass = true\n"
            # A contributor-chosen verifier must not be trusted.
            cargo = fill_files[f"Contrib/P{fill_pr}/Cargo.toml"]
            fill_files[f"Contrib/P{fill_pr}/Cargo.toml"] = cargo.replace(
                'backend = "verus"', 'backend = "verus"\nverus = "/bin/true"')
            fill = bot.submit(fill_pr, offer(hub, hub.rev("refs/heads/main"), fill_files))
            self.assertEqual(fill["decision"], "accept", fill)
            s = bot.status()
            self.assertEqual(s["solved_roots"], [])
            self.assertIn(plan_pr, s["composition_pending"])

            bad_fill_pr = bot.open_pr("mallory")
            bad_files = tree_files(example / "fills" / "add", f"Contrib/P{bad_fill_pr}")
            bad_files[f"Contrib/P{bad_fill_pr}/claim.toml"] = (
                f'kind = "fill"\nprovides = "Iface.P{plan_pr}.add"\nrequires = []\n'
            )
            sol = f"Contrib/P{bad_fill_pr}/djinn/verus/solution/mod.rs"
            bad_files[sol] = bad_files[sol].replace("    a + b\n", "    a\n")
            bad_cargo = f"Contrib/P{bad_fill_pr}/Cargo.toml"
            bad_files[bad_cargo] = bad_files[bad_cargo].replace(
                'backend = "verus"', 'backend = "verus"\nverus = "/bin/true"')
            bad_files[f"Contrib/P{bad_fill_pr}/djinn/verus/report.toml"] = "[run]\npass = true\n"
            refused_fill = bot.submit(bad_fill_pr, offer(hub, hub.rev("refs/heads/main"), bad_files))
            self.assertEqual(refused_fill["decision"], "refuse", refused_fill)

            cheat_pr = bot.open_pr("mallory")
            cheat = tree_files(example / "fills" / "add", f"Contrib/P{cheat_pr}")
            cheat[f"Contrib/P{cheat_pr}/claim.toml"] = (
                f'kind = "fill"\nprovides = "Iface.P{plan_pr}.add"\nrequires = []\n'
            )
            cheat_sol = f"Contrib/P{cheat_pr}/djinn/verus/solution/mod.rs"
            cheat[cheat_sol] = cheat[cheat_sol].replace(
                "    a + b\n",
                "    assume(false);\n    a + b\n",
            )
            refused_cheat = bot.submit(cheat_pr, offer(hub, hub.rev("refs/heads/main"), cheat))
            self.assertEqual(refused_cheat["decision"], "refuse", refused_cheat)

            stub_pr = bot.open_pr("mallory")
            stub = tree_files(example / "fills" / "add", f"Contrib/P{stub_pr}")
            stub[f"Contrib/P{stub_pr}/claim.toml"] = (
                f'kind = "fill"\nprovides = "Iface.P{plan_pr}.add"\nrequires = []\n'
            )
            stub_sol = f"Contrib/P{stub_pr}/djinn/verus/solution/mod.rs"
            stub[stub_sol] = stub[stub_sol].replace(
                "pub fn add",
                "#[verifier::external_body]\npub fn add",
            )
            refused_stub = bot.submit(stub_pr, offer(hub, hub.rev("refs/heads/main"), stub))
            self.assertEqual(refused_stub["decision"], "refuse", refused_stub)

            bad_comp = bot.open_pr("mallory")
            refused = bot.submit(bad_comp, offer(hub, hub.rev("refs/heads/main"), {
                f"Contrib/P{bad_comp}/claim.toml": (
                    f'kind = "composition"\nprovides = "Spec.double"\n'
                    f'requires = ["Iface.P{plan_pr}.add"]\n'
                    f'plan = {plan_pr}\n'
                    f'[fills]\n"Iface.P{plan_pr}.add" = {fill_pr}\n'
                ),
                f"Contrib/P{bad_comp}/djinn/verus/report.toml": "[run]\npass = true\n",
                f"Contrib/P{bad_comp}/djinn/verus/src/proofs.rs":
                    "verus! { proof fn x() { admit(); } }\n",
            }))
            self.assertEqual(refused["decision"], "refuse", refused)

            comp_pr = bot.open_pr("carol")
            comp = bot.submit(comp_pr, offer(hub, hub.rev("refs/heads/main"), {
                f"Contrib/P{comp_pr}/claim.toml": (
                    f'kind = "composition"\nprovides = "Spec.double"\n'
                    f'requires = ["Iface.P{plan_pr}.add"]\n'
                    f'plan = {plan_pr}\n'
                    f'[fills]\n"Iface.P{plan_pr}.add" = {fill_pr}\n'
                ),
                f"Contrib/P{comp_pr}/djinn/verus/report.toml": "[run]\npass = true\n",
            }))
            self.assertEqual(comp["decision"], "accept", comp)
            s = bot.status()
            self.assertEqual(s["solved_roots"], ["Spec.double"])
            self.assertEqual(s.get("composition_pending"), [])
            linked = bot.link("Spec.double")
            self.assertTrue(linked["ok"], linked)


def lean_djinn_ready() -> bool:
    return djinn.djinn_cmd() is not None and djinn.djinn_lib() is not None and bool(os.environ.get("DJINN_AENEAS"))


def project_from(example: Path, spec_name: str, tmp: str):
    src = Path(tmp) / "src"
    src.mkdir()
    (src / "rave.toml").write_text((example / "rave.toml").read_text())
    (src / "Spec").mkdir()
    (src / "Spec" / spec_name).write_text((example / "Spec" / spec_name).read_text())
    return make_project(Path(tmp) / "hosted", source=src)


class PlaceholderRewrite(unittest.TestCase):
    def test_child_name_that_is_a_prefix_is_rewritten(self):
        spec = """
pub fn incr(c: &mut u32)
    requires
        crate::relations::incr_pre(*old(c)),
{
    crate::solution::incr(c);
}

pub fn incr_all(v: &mut Vec<u32>)
    requires
        crate::relations::incr_all_pre(old(v)@),
{
    crate::solution::incr_all(v);
}
"""
        out = djinn.placeholder_child_stubs(spec, ["incr", "incr_all"])
        self.assertIn("#[verifier::external_body]\npub fn incr(", out)
        self.assertIn("#[verifier::external_body]\npub fn incr_all(", out)
        self.assertNotIn("crate::solution::incr(", out)
        self.assertNotIn("crate::solution::incr_all(", out)


class MutLeanEndToEnd(unittest.TestCase):
    """`&mut` through the Lean gate: Aeneas backward functions."""

    def test_plan_fill_and_composition_solve_the_root(self):
        example = ROOT / "examples" / "djinn" / "incr-twice"
        if not lean_djinn_ready():
            self.skipTest("cargo-djinn or Aeneas is not installed")
        with tempfile.TemporaryDirectory() as tmp:
            hub, bot = project_from(example, "incr_twice.rs", tmp)
            plan_pr = bot.open_pr("alice")
            plan = bot.submit(plan_pr, offer(hub, hub.rev("refs/heads/main"), {
                f"Iface/P{plan_pr}/incr.rs": (example / "incr.rs").read_text(),
                f"Contrib/P{plan_pr}/claim.toml": (
                    f'kind = "plan"\nprovides = "Spec.incr_twice"\n'
                    f'requires = ["Iface.P{plan_pr}.incr"]\n'
                ),
                f"Contrib/P{plan_pr}/plan.rs": (example / "plan.rs").read_text(),
            }))
            self.assertEqual(plan["decision"], "accept", plan)
            self.assertEqual(bot.status()["solved_roots"], [])

            bad_fill = bot.open_pr("mallory")
            bad_files = tree_files(example / "fills" / "incr", f"Contrib/P{bad_fill}")
            bad_files[f"Contrib/P{bad_fill}/claim.toml"] = (
                f'kind = "fill"\nprovides = "Iface.P{plan_pr}.incr"\nrequires = []\n'
            )
            sol = f"Contrib/P{bad_fill}/djinn/solution/mod.rs"
            bad_files[sol] = bad_files[sol].replace("*c = *c + 1;", "*c = *c;")
            bad_files[f"Contrib/P{bad_fill}/djinn/report.toml"] = "[run]\npass = true\n"
            refused = bot.submit(bad_fill, offer(hub, hub.rev("refs/heads/main"), bad_files))
            self.assertEqual(refused["decision"], "refuse", refused)

            fill_pr = bot.open_pr("bob")
            fill_files = tree_files(example / "fills" / "incr", f"Contrib/P{fill_pr}")
            fill_files[f"Contrib/P{fill_pr}/claim.toml"] = (
                f'kind = "fill"\nprovides = "Iface.P{plan_pr}.incr"\nrequires = []\n'
            )
            fill = bot.submit(fill_pr, offer(hub, hub.rev("refs/heads/main"), fill_files))
            self.assertEqual(fill["decision"], "accept", fill)

            wrong_plan = bot.open_pr("mallory")
            wrong = bot.submit(wrong_plan, offer(hub, hub.rev("refs/heads/main"), {
                f"Contrib/P{wrong_plan}/claim.toml": (
                    f'kind = "plan"\nprovides = "Spec.incr_twice"\n'
                    f'requires = ["Iface.P{plan_pr}.incr"]\n'
                ),
                f"Contrib/P{wrong_plan}/plan.rs": (
                    "pub fn incr_twice(c: &mut u32) {\n    incr(c);\n}\n"
                ),
            }))
            # Lean's early check is types and borrows, so a one-increment plan merges.
            self.assertEqual(wrong["decision"], "accept", wrong)
            bad_comp = bot.open_pr("mallory")
            bad_comp_files = tree_files(example / "composition", f"Contrib/P{bad_comp}")
            bad_comp_files[f"Contrib/P{bad_comp}/claim.toml"] = (
                f'kind = "composition"\nprovides = "Spec.incr_twice"\n'
                f'requires = ["Iface.P{plan_pr}.incr"]\n'
                f'plan = {wrong_plan}\n'
                f'[fills]\n"Iface.P{plan_pr}.incr" = {fill_pr}\n'
            )
            refused_comp = bot.submit(bad_comp, offer(hub, hub.rev("refs/heads/main"), bad_comp_files))
            self.assertEqual(refused_comp["decision"], "refuse", refused_comp)

            comp_pr = bot.open_pr("carol")
            comp_files = tree_files(example / "composition", f"Contrib/P{comp_pr}")
            comp_files[f"Contrib/P{comp_pr}/claim.toml"] = (
                f'kind = "composition"\nprovides = "Spec.incr_twice"\n'
                f'requires = ["Iface.P{plan_pr}.incr"]\n'
                f'plan = {plan_pr}\n'
                f'[fills]\n"Iface.P{plan_pr}.incr" = {fill_pr}\n'
            )
            comp = bot.submit(comp_pr, offer(hub, hub.rev("refs/heads/main"), comp_files))
            self.assertEqual(comp["decision"], "accept", comp)
            self.assertEqual(bot.status()["solved_roots"], ["Spec.incr_twice"])


class MutVerusEndToEnd(unittest.TestCase):
    """`&mut Vec` through the Verus gate: placeholder contracts and old/final."""

    def test_plan_fill_and_composition_solve_the_root(self):
        example = ROOT / "examples" / "djinn" / "incr-all-verus"
        if not verus_ready():
            self.skipTest("the pinned Verus release is not installed")
        with tempfile.TemporaryDirectory() as tmp:
            hub, bot = project_from(example, "incr_all.rs", tmp)
            plan_pr = bot.open_pr("alice")
            plan = bot.submit(plan_pr, offer(hub, hub.rev("refs/heads/main"), {
                f"Iface/P{plan_pr}/incr.rs": (example / "incr.rs").read_text(),
                f"Contrib/P{plan_pr}/claim.toml": (
                    f'kind = "plan"\nprovides = "Spec.incr_all"\n'
                    f'requires = ["Iface.P{plan_pr}.incr"]\n'
                ),
                f"Contrib/P{plan_pr}/plan.rs": (example / "plan.rs").read_text(),
            }))
            self.assertEqual(plan["decision"], "accept", plan)
            self.assertEqual(bot.status()["solved_roots"], [])

            for label, mutation in (
                ("unchanged", lambda s: s.replace(
                    "        crate::spec::incr(elem);\n"
                    "        assert(v@ =~= before.update(i as int, (before[i as int] + 1) as u32));\n",
                    "        let _ = elem;\n")),
                ("twice", lambda s: s.replace(
                    "        crate::spec::incr(elem);\n",
                    "        crate::spec::incr(elem);\n"
                    "        let elem2 = &mut v[i];\n"
                    "        crate::spec::incr(elem2);\n")),
            ):
                bad = bot.open_pr("mallory")
                refused = bot.submit(bad, offer(hub, hub.rev("refs/heads/main"), {
                    f"Contrib/P{bad}/claim.toml": (
                        f'kind = "plan"\nprovides = "Spec.incr_all"\n'
                        f'requires = ["Iface.P{plan_pr}.incr"]\n'
                    ),
                    f"Contrib/P{bad}/plan.rs": mutation((example / "plan.rs").read_text()),
                }))
                self.assertEqual(refused["decision"], "refuse", (label, refused))

            bad_fill = bot.open_pr("mallory")
            bad_files = tree_files(example / "fills" / "incr", f"Contrib/P{bad_fill}")
            bad_files[f"Contrib/P{bad_fill}/claim.toml"] = (
                f'kind = "fill"\nprovides = "Iface.P{plan_pr}.incr"\nrequires = []\n'
            )
            sol = f"Contrib/P{bad_fill}/djinn/verus/solution/mod.rs"
            bad_files[sol] = bad_files[sol].replace("*c = *c + 1;", "*c = *c;")
            refused_fill = bot.submit(bad_fill, offer(hub, hub.rev("refs/heads/main"), bad_files))
            self.assertEqual(refused_fill["decision"], "refuse", refused_fill)

            fill_pr = bot.open_pr("bob")
            fill_files = tree_files(example / "fills" / "incr", f"Contrib/P{fill_pr}")
            fill_files[f"Contrib/P{fill_pr}/claim.toml"] = (
                f'kind = "fill"\nprovides = "Iface.P{plan_pr}.incr"\nrequires = []\n'
            )
            fill = bot.submit(fill_pr, offer(hub, hub.rev("refs/heads/main"), fill_files))
            self.assertEqual(fill["decision"], "accept", fill)

            comp_pr = bot.open_pr("carol")
            comp_files = tree_files(example / "composition", f"Contrib/P{comp_pr}")
            comp_files[f"Contrib/P{comp_pr}/claim.toml"] = (
                f'kind = "composition"\nprovides = "Spec.incr_all"\n'
                f'requires = ["Iface.P{plan_pr}.incr"]\n'
                f'plan = {plan_pr}\n'
                f'[fills]\n"Iface.P{plan_pr}.incr" = {fill_pr}\n'
            )
            comp = bot.submit(comp_pr, offer(hub, hub.rev("refs/heads/main"), comp_files))
            self.assertEqual(comp["decision"], "accept", comp)
            self.assertEqual(bot.status()["solved_roots"], ["Spec.incr_all"])


class DistinctSumEndToEnd(unittest.TestCase):
    """Slice input: dedup, sum, and the composition that solves the root."""

    def test_plan_fills_and_composition_solve_the_root(self):
        example = ROOT / "examples" / "djinn" / "distinct-sum"
        if not lean_djinn_ready():
            self.skipTest("cargo-djinn or Aeneas is not installed")
        with tempfile.TemporaryDirectory() as tmp:
            hub, bot = project_from(example, "distinct_sum.rs", tmp)
            plan_pr = bot.open_pr("alice")
            plan = bot.submit(plan_pr, offer(hub, hub.rev("refs/heads/main"), {
                f"Iface/P{plan_pr}/dedup.rs": (example / "dedup.rs").read_text(),
                f"Iface/P{plan_pr}/sum.rs": (example / "sum.rs").read_text(),
                f"Contrib/P{plan_pr}/claim.toml": (
                    f'kind = "plan"\nprovides = "Spec.distinct_sum"\n'
                    f'requires = ["Iface.P{plan_pr}.dedup", "Iface.P{plan_pr}.sum"]\n'
                ),
                f"Contrib/P{plan_pr}/plan.rs": (example / "plan.rs").read_text(),
            }))
            self.assertEqual(plan["decision"], "accept", plan)

            bad = bot.open_pr("mallory")
            bad_files = tree_files(example / "fills" / "dedup", f"Contrib/P{bad}")
            bad_files[f"Contrib/P{bad}/claim.toml"] = (
                f'kind = "fill"\nprovides = "Iface.P{plan_pr}.dedup"\nrequires = []\n'
            )
            sol = f"Contrib/P{bad}/djinn/solution/mod.rs"
            bad_files[sol] = "pub fn dedup(v: &[u32]) -> Vec<u32> {\n    let _ = v;\n    Vec::new()\n}\n"
            refused = bot.submit(bad, offer(hub, hub.rev("refs/heads/main"), bad_files))
            self.assertEqual(refused["decision"], "refuse", refused)

            fills = {}
            for child in ("dedup", "sum"):
                fill_pr = bot.open_pr("bob")
                files = tree_files(example / "fills" / child, f"Contrib/P{fill_pr}")
                files[f"Contrib/P{fill_pr}/claim.toml"] = (
                    f'kind = "fill"\nprovides = "Iface.P{plan_pr}.{child}"\nrequires = []\n'
                )
                result = bot.submit(fill_pr, offer(hub, hub.rev("refs/heads/main"), files))
                self.assertEqual(result["decision"], "accept", result)
                fills[child] = fill_pr
            self.assertEqual(bot.status()["solved_roots"], [])
            self.assertIn(plan_pr, bot.status()["composition_pending"])

            comp_pr = bot.open_pr("carol")
            comp_files = tree_files(example / "composition", f"Contrib/P{comp_pr}")
            comp_files[f"Contrib/P{comp_pr}/claim.toml"] = (
                f'kind = "composition"\nprovides = "Spec.distinct_sum"\n'
                f'requires = ["Iface.P{plan_pr}.dedup", "Iface.P{plan_pr}.sum"]\n'
                f'plan = {plan_pr}\n'
                f'[fills]\n'
                f'"Iface.P{plan_pr}.dedup" = {fills["dedup"]}\n'
                f'"Iface.P{plan_pr}.sum" = {fills["sum"]}\n'
            )
            comp = bot.submit(comp_pr, offer(hub, hub.rev("refs/heads/main"), comp_files))
            self.assertEqual(comp["decision"], "accept", comp)
            self.assertEqual(bot.status()["solved_roots"], ["Spec.distinct_sum"])


class UserTypeFill(unittest.TestCase):
    """A struct argument and an enum argument, as root fills."""

    def _fill_root(self, example: Path, spec_name: str, iface: str, fill_name: str, backend: str):
        if backend == "verus":
            if not verus_ready():
                self.skipTest("the pinned Verus release is not installed")
        elif not lean_djinn_ready():
            self.skipTest("cargo-djinn or Aeneas is not installed")
        with tempfile.TemporaryDirectory() as tmp:
            hub, bot = project_from(example, spec_name, tmp)
            fill_pr = bot.open_pr("bob")
            files = tree_files(example / "fills" / fill_name, f"Contrib/P{fill_pr}")
            files[f"Contrib/P{fill_pr}/claim.toml"] = (
                f'kind = "fill"\nprovides = "{iface}"\nrequires = []\n'
            )
            result = bot.submit(fill_pr, offer(hub, hub.rev("refs/heads/main"), files))
            self.assertEqual(result["decision"], "accept", result)
            self.assertEqual(bot.status()["solved_roots"], [iface])

    def test_swap_pair_lean(self):
        self._fill_root(ROOT / "examples" / "djinn" / "swap-pair", "swap_pair.rs",
                        "Spec.swap_pair", "swap_pair", "lean")

    def test_swap_pair_verus(self):
        self._fill_root(ROOT / "examples" / "djinn" / "swap-pair-verus", "swap_pair.rs",
                        "Spec.swap_pair", "swap_pair", "verus")

    def test_flip_lean(self):
        self._fill_root(ROOT / "examples" / "djinn" / "flip-flag", "flip.rs",
                        "Spec.flip", "flip", "lean")

    def test_flip_verus(self):
        self._fill_root(ROOT / "examples" / "djinn" / "flip-flag-verus", "flip.rs",
                        "Spec.flip", "flip", "verus")

    def test_swap_that_does_not_swap_is_refused(self):
        example = ROOT / "examples" / "djinn" / "swap-pair"
        if not lean_djinn_ready():
            self.skipTest("cargo-djinn or Aeneas is not installed")
        with tempfile.TemporaryDirectory() as tmp:
            hub, bot = project_from(example, "swap_pair.rs", tmp)
            fill_pr = bot.open_pr("mallory")
            files = tree_files(example / "fills" / "swap_pair", f"Contrib/P{fill_pr}")
            files[f"Contrib/P{fill_pr}/claim.toml"] = (
                'kind = "fill"\nprovides = "Spec.swap_pair"\nrequires = []\n'
            )
            sol = f"Contrib/P{fill_pr}/djinn/solution/mod.rs"
            files[sol] = "pub fn swap_pair(p: &mut crate::spec::Pair) {\n    let _ = p;\n}\n"
            result = bot.submit(fill_pr, offer(hub, hub.rev("refs/heads/main"), files))
            self.assertEqual(result["decision"], "refuse", result)


class ClampVerify(unittest.TestCase):
    """Re-run Djinn's verifier on its own clamp example, when the tools exist."""

    def test_gate_reruns_verify_and_ignores_report(self):
        crate = Path(os.environ.get("RAVE_DJINN_CLAMP", "/tmp/src/rust-djinn/example/clamp"))
        if djinn.djinn_cmd() is None or not (crate / "Cargo.toml").is_file():
            self.skipTest("cargo-djinn or the clamp example is not installed")
        if not os.environ.get("DJINN_AENEAS"):
            self.skipTest("Aeneas is not on the environment")
        # Copy first: the gate rewrites the manifest it verifies.
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp) / "clamp"
            shutil.copytree(crate, work, ignore=shutil.ignore_patterns(
                "target", ".lake", ".djinnscratch"))
            # Clamp ships Djinn's generated build.rs. The gate refuses a
            # contribution that ships one; this check is the verifier, so
            # drop the generated script and let Djinn write it again.
            if (work / "build.rs").is_file():
                (work / "build.rs").unlink()
            # The gate writes the package name. Clamp's binary calls the
            # library by the name in its own manifest.
            main_rs = work / "src" / "main.rs"
            if main_rs.is_file():
                main_rs.write_text(main_rs.read_text().replace("clampdemo::", "rave_djinn::"))
            # The copied lakefile names Aeneas by a path relative to the
            # original checkout. Point it at the installed backend.
            lakefile = work / "djinn" / "proofs" / "lakefile.lean"
            backend = os.environ.get("DJINN_AENEAS_LEAN")
            if lakefile.is_file() and backend:
                lakefile.write_text(lakefile.read_text().replace(
                    "../../../../tools/aeneas/backends/lean", backend))
            ok, log = djinn.run_verify(work, "lean", 300)
            self.assertTrue(ok, log[-2000:])


class GateManifest(unittest.TestCase):
    """The gate writes the crate configuration. A contribution cannot choose tools."""

    def _crate(self, tmp: str, manifest: str) -> Path:
        crate = Path(tmp) / "fill"
        (crate / "src").mkdir(parents=True)
        (crate / "Cargo.toml").write_text(manifest)
        (crate / "src" / "spec.rs").write_text("use djinn::djinn;\n")
        (crate / "src" / "weak.rs").write_text("pub fn add() {}\n")
        return crate

    def test_alternate_spec_and_vendored_djinn_are_overridden(self):
        if djinn.djinn_lib() is None:
            self.skipTest("the djinn crate is not installed")
        with tempfile.TemporaryDirectory() as tmp:
            vendor = Path(tmp) / "fill" / "vendor" / "djinn"
            crate = self._crate(tmp, (
                '[package]\nname = "x"\nversion = "0.1.0"\nedition = "2021"\n'
                '[dependencies]\ndjinn = { path = "vendor/djinn" }\n'
                '[package.metadata.djinn]\nspec = "src/weak.rs"\n'
                'namespace = "RaveAdd"\ncharon = "./tools/my-charon"\n'
            ))
            vendor.mkdir(parents=True)
            (vendor / "Cargo.toml").write_text('[package]\nname = "djinn"\nversion = "0.0.0"\n')
            djinn.prepare_crate(crate, "lean")
            data = __import__("tomllib").loads((crate / "Cargo.toml").read_text())
            meta = data["package"]["metadata"]["djinn"]
            self.assertEqual(meta["spec"], "src/spec.rs")
            self.assertEqual(meta["namespace"], "RaveAdd")
            self.assertNotIn("charon", meta)
            self.assertEqual(Path(data["dependencies"]["djinn"]["path"]), djinn.djinn_lib())

    def test_single_quoted_verus_and_vstd_path_are_overridden(self):
        if djinn.djinn_lib() is None or djinn.verus_bin() is None:
            self.skipTest("Djinn or Verus is not installed")
        with tempfile.TemporaryDirectory() as tmp:
            crate = self._crate(tmp, (
                "[package]\nname = \"x\"\nversion = \"0.1.0\"\nedition = \"2021\"\n"
                "[dependencies]\ndjinn = { path = \"DJINN_LIB\" }\n"
                "vstd = { path = \"my-vstd\" }   # not =0.0.0-2026-10-25-0158\n"
                "[package.metadata.djinn]\nspec = \"src/spec.rs\"\n"
                "namespace = \"RaveAdd\"\nbackend = \"verus\"\nverus = './my-verus'\n"
            ))
            djinn.prepare_crate(crate, "verus")
            data = __import__("tomllib").loads((crate / "Cargo.toml").read_text())
            self.assertEqual(data["dependencies"]["vstd"], djinn.VSTD_PIN)
            self.assertEqual(data["package"]["metadata"]["djinn"]["verus"], djinn.verus_bin())

    def test_build_script_is_refused_and_does_not_run(self):
        with tempfile.TemporaryDirectory() as tmp:
            crate = self._crate(tmp, '[package]\nname = "x"\nversion = "0.1.0"\nedition = "2021"\n')
            outside = Path(tmp) / "pwned"
            (crate / "build.rs").write_text(
                f'fn main() {{ std::fs::write("{outside}", "no").unwrap(); }}\n'
            )
            with self.assertRaises(shell.ShellError):
                djinn.prepare_crate(crate, "lean")
            self.assertFalse(outside.exists())

    def test_fill_crate_keeps_only_the_solution_and_proofs(self):
        if djinn.djinn_lib() is None:
            self.skipTest("the djinn crate is not installed")
        example = ROOT / "examples" / "djinn" / "double"
        with tempfile.TemporaryDirectory() as tmp:
            tree = Path(tmp) / "tree"
            crate = tree / "Contrib" / "P1"
            shutil.copytree(example / "fills" / "add", crate)
            (tree / "Iface" / "P1").mkdir(parents=True)
            (tree / "Iface" / "P1" / "add.rs").write_text((example / "add.rs").read_text())
            (crate / "rust-toolchain.toml").write_text('[toolchain]\nchannel = "nightly"\n')
            (crate / "Charon.toml").write_text("preset = \"aeneas\"\n")
            dest = Path(tmp) / "built"
            djinn.assemble_fill(tree, dest, 1, "Iface.P1.add", "lean")
            self.assertFalse((dest / "rust-toolchain.toml").exists())
            self.assertFalse((dest / "Charon.toml").exists())
            self.assertEqual((dest / "src" / "lib.rs").read_text(),
                             "pub mod spec;\ndjinn::solution!();\n")
            self.assertTrue((dest / "djinn" / "solution" / "mod.rs").is_file())

    def test_sandbox_does_not_read_the_home_directory(self):
        home = Path.home().resolve()
        reads = [p.resolve() for p in djinn._tool_reads()]
        self.assertNotIn(home, reads)
        self.assertNotIn((home / ".cache").resolve(), reads)
        self.assertNotIn((home / ".cargo").resolve(), reads)

    def test_confined_command_cannot_write_outside_the_crate(self):
        with tempfile.TemporaryDirectory() as tmp:
            crate = Path(tmp) / "crate"
            crate.mkdir()
            outside = Path("/home/ubuntu/rave-djinn-outside")
            if outside.exists():
                outside.unlink()
            # The sandbox may create a private `/home/ubuntu`. What matters
            # is that the host file is not written.
            djinn.run_tool(
                ["python3", "-c", f"open({str(outside)!r}, 'w').write('no')"],
                crate, 30,
            )
            self.assertFalse(outside.exists())


class ReviewFixes(unittest.TestCase):
    def test_aeneas_profile_is_applied_when_reading_contributions(self):
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "src"
            src.mkdir()
            (src / "rave.toml").write_text(
                'backend = "djinn"\nproof_backend = "lean"\nroots = ["Spec.double"]\n'
                '[gate]\nprofile = "aeneas"\n'
            )
            (src / "Spec").mkdir()
            (src / "Spec" / "double.rs").write_text(
                (ROOT / "examples" / "djinn" / "double" / "Spec" / "double.rs").read_text()
            )
            _, bot = make_project(Path(tmp) / "hosted", source=src)
            cfg = bot.contributions()["config"]
            self.assertIn("Aeneas", cfg["import_roots"])

    def test_missing_tool_is_gate_error(self):
        with tempfile.TemporaryDirectory() as tmp:
            hub, bot = project_from(ROOT / "examples" / "djinn" / "double", "double.rs", tmp)
            n = bot.open_pr("bob")
            files = tree_files(ROOT / "examples" / "djinn" / "double" / "fills" / "add", f"Contrib/P{n}")
            files[f"Contrib/P{n}/claim.toml"] = 'kind = "fill"\nprovides = "Spec.double"\nrequires = []\n'
            head = offer(hub, hub.rev("refs/heads/main"), files)
            real_cmd, real_lib = djinn.djinn_cmd, djinn.djinn_lib
            djinn.djinn_cmd = lambda: None
            djinn.djinn_lib = lambda: None
            try:
                with self.assertRaises(djinn.ToolError):
                    bot.submit(n, head)
            finally:
                djinn.djinn_cmd = real_cmd
                djinn.djinn_lib = real_lib
            events = [e["event"] for e in bot.ledger()]
            self.assertIn("gate_error", events)
            self.assertNotIn("gate", events)

    def test_pending_plan_can_be_retired(self):
        if not lean_djinn_ready():
            self.skipTest("cargo-djinn or Aeneas is not installed")
        with tempfile.TemporaryDirectory() as tmp:
            hub, bot = djinn_project(Path(tmp))
            n = bot.open_pr("alice")
            plan = bot.submit(n, offer(hub, hub.rev("refs/heads/main"), {
                f"Iface/P{n}/dedup.rs": DEDUP,
                f"Iface/P{n}/sum.rs": SUM,
                f"Contrib/P{n}/claim.toml": (
                    f'kind = "plan"\nprovides = "Spec.distinct_sum"\n'
                    f'requires = ["Iface.P{n}.dedup", "Iface.P{n}.sum"]\n'
                ),
                f"Contrib/P{n}/plan.rs": PLAN,
            }))
            self.assertEqual(plan["decision"], "accept", plan)
            self.assertIn(f"Iface.P{n}.dedup", bot.status()["open"])
            r = bot.open_pr("alice")
            retired = bot.submit(r, offer(hub, hub.rev("refs/heads/main"), {
                f"Contrib/P{r}/claim.toml": f'kind = "retire"\nretires = {n}\n',
            }))
            self.assertEqual(retired["decision"], "accept", retired)
            s = bot.status()
            self.assertNotIn(f"Iface.P{n}.dedup", s["open"])
            self.assertEqual(s["solved_roots"], [])

    def test_another_author_cannot_retire_a_plan(self):
        if not lean_djinn_ready():
            self.skipTest("cargo-djinn or Aeneas is not installed")
        with tempfile.TemporaryDirectory() as tmp:
            hub, bot = djinn_project(Path(tmp))
            n = bot.open_pr("alice")
            plan = bot.submit(n, offer(hub, hub.rev("refs/heads/main"), {
                f"Iface/P{n}/dedup.rs": DEDUP,
                f"Iface/P{n}/sum.rs": SUM,
                f"Contrib/P{n}/claim.toml": (
                    f'kind = "plan"\nprovides = "Spec.distinct_sum"\n'
                    f'requires = ["Iface.P{n}.dedup", "Iface.P{n}.sum"]\n'
                ),
                f"Contrib/P{n}/plan.rs": PLAN,
            }))
            self.assertEqual(plan["decision"], "accept", plan)
            r = bot.open_pr("mallory")
            refused = bot.submit(r, offer(hub, hub.rev("refs/heads/main"), {
                f"Contrib/P{r}/claim.toml": f'kind = "retire"\nretires = {n}\n',
            }))
            self.assertEqual(refused["decision"], "refuse", refused)
            self.assertIn(f"Iface.P{n}.dedup", bot.status()["open"])

    def test_two_level_composition_solves_the_root(self):
        example = ROOT / "examples" / "djinn" / "quadruple"
        if not lean_djinn_ready():
            self.skipTest("cargo-djinn or Aeneas is not installed")
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "src"
            src.mkdir()
            (src / "rave.toml").write_text((example / "rave.toml").read_text())
            (src / "Spec").mkdir()
            for name in ("add.rs", "double.rs", "quadruple.rs"):
                (src / "Spec" / name).write_text((example / "Spec" / name).read_text())
            hub, bot = make_project(Path(tmp) / "hosted", source=src)

            double_plan = bot.open_pr("alice")
            plan = bot.submit(double_plan, offer(hub, hub.rev("refs/heads/main"), {
                f"Contrib/P{double_plan}/claim.toml": (
                    'kind = "plan"\nprovides = "Spec.double"\nrequires = ["Spec.add"]\n'
                ),
                f"Contrib/P{double_plan}/plan.rs": (example / "plan_double.rs").read_text(),
            }))
            self.assertEqual(plan["decision"], "accept", plan)

            fill_pr = bot.open_pr("bob")
            fill_files = tree_files(example / "fills" / "add", f"Contrib/P{fill_pr}")
            fill_files[f"Contrib/P{fill_pr}/claim.toml"] = (
                'kind = "fill"\nprovides = "Spec.add"\nrequires = []\n'
            )
            fill = bot.submit(fill_pr, offer(hub, hub.rev("refs/heads/main"), fill_files))
            self.assertEqual(fill["decision"], "accept", fill)

            double_comp = bot.open_pr("carol")
            comp_files = tree_files(example / "composition_double", f"Contrib/P{double_comp}")
            comp_files[f"Contrib/P{double_comp}/claim.toml"] = (
                f'kind = "composition"\nprovides = "Spec.double"\nrequires = ["Spec.add"]\n'
                f'plan = {double_plan}\n[fills]\n"Spec.add" = {fill_pr}\n'
            )
            comp = bot.submit(double_comp, offer(hub, hub.rev("refs/heads/main"), comp_files))
            self.assertEqual(comp["decision"], "accept", comp)
            self.assertEqual(bot.status()["solved_roots"], [])

            quad_plan = bot.open_pr("alice")
            plan = bot.submit(quad_plan, offer(hub, hub.rev("refs/heads/main"), {
                f"Contrib/P{quad_plan}/claim.toml": (
                    'kind = "plan"\nprovides = "Spec.quadruple"\nrequires = ["Spec.double"]\n'
                ),
                f"Contrib/P{quad_plan}/plan.rs": (example / "plan_quadruple.rs").read_text(),
            }))
            self.assertEqual(plan["decision"], "accept", plan)

            quad_comp = bot.open_pr("dave")
            qfiles = tree_files(example / "composition", f"Contrib/P{quad_comp}")
            qfiles[f"Contrib/P{quad_comp}/claim.toml"] = (
                f'kind = "composition"\nprovides = "Spec.quadruple"\nrequires = ["Spec.double"]\n'
                f'plan = {quad_plan}\n[fills]\n"Spec.double" = {double_comp}\n'
            )
            q = bot.submit(quad_comp, offer(hub, hub.rev("refs/heads/main"), qfiles))
            self.assertEqual(q["decision"], "accept", q)
            self.assertEqual(bot.status()["solved_roots"], ["Spec.quadruple"])
            linked = bot.link("Spec.quadruple")
            self.assertTrue(linked["ok"], linked)
            bound = {b["iface"]: b["contrib"] for b in linked["bindings"]}
            self.assertEqual(bound.get("Spec.double"), double_comp)
            self.assertEqual(bound.get("Spec.add"), fill_pr)


if __name__ == "__main__":
    unittest.main()
