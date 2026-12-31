"""A project from its first plan to a linked, running root, and after."""

import json
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

from support import ProjectCase, chain_ok, offer
from sources import (DEEP, DEEP_PLAN, DEEP_TO_NEG, FILL, FOLD, IDENTITY, MAX, NEG, NEG_PLAN, NEG_REFUTED, PLAN, REUSE,
                     WITHDRAW, benign, fill_in, pos)
from rave import blueprint, shell

#: `lake comparator` needs the bwrap sandbox. Without it links stay at level
#: `compiled` and the strong-tier assertions are skipped.
STRONG = shutil.which("bwrap") is not None


class Life(ProjectCase):
    def test_life(self):
        hub, bot = self.hub, self.bot

        s = bot.status()
        self.assertEqual(s["open"], ["Spec.PayAll", "Spec.MaxSpec", "Spec.Pos", "Spec.Report"])
        self.assertEqual(s["witnesses"], [])

        # P1: a plan for PayAll, with the interface it introduces.
        p1 = self.merge("alice", lambda n: {
            f"Iface/P{n}/Withdraw.lean": fill_in(WITHDRAW, n),
            f"Contrib/P{n}.lean": fill_in(PLAN, n)})
        w = f"Iface.P{p1}.Withdraw"
        s = bot.status()
        self.assertIn(w, s["open"])
        self.assertEqual(s["solved_roots"], [])
        self.assertEqual(s["contributions"],
                         [{"id": p1, "provides": "Spec.PayAll", "requires": [w], "imports": [],
                           "verified": False, "composition": "proved"}])

        # P2: a plan that goes nowhere, merged before any fill exists.
        p2 = self.merge("mallory", lambda n: {f"Contrib/P{n}.lean": fill_in(IDENTITY, n, W=p1)})
        self.assertEqual(bot.status()["solved_roots"], [])

        # P3: the fill. PayAll is solved, and its witnesses skip the loop.
        p3 = self.merge("bob", lambda n: {f"Contrib/P{n}.lean": fill_in(FILL, n, W=p1)})
        s = bot.status()
        self.assertEqual(s["solved_roots"], ["Spec.PayAll"])
        self.assertEqual({x["iface"]: x["contrib"] for x in s["witnesses"]},
                         {w: p3, "Spec.PayAll": p1})
        self.assertNotIn(w, s["open"])
        self.assertFalse(s["alarm"])

        # P4, P5: a library file, and a fill of another root that imports it.
        p4 = self.merge("carol", lambda n: {f"Lib/P{n}/Fold.lean": fill_in(FOLD, n)})
        p5 = self.merge("carol", lambda n: {f"Contrib/P{n}.lean": fill_in(MAX, n, L=p4)})
        # P6: a second fill of Withdraw that imports the first one's code.
        p6 = self.merge("dave", lambda n: {f"Contrib/P{n}.lean": fill_in(REUSE, n, W=p1, F=p3)})
        # P7: ordinary Lean of many kinds is accepted under the default policy.
        self.merge("erin", lambda n: {f"Lib/P{n}/Benign.lean": benign(n)})
        s = bot.status()
        self.assertEqual(sorted(s["solved_roots"]), ["Spec.MaxSpec", "Spec.PayAll"])
        self.assertEqual(s["open"], ["Spec.Pos", "Spec.Report"])
        by_id = {c["id"]: c for c in s["contributions"]}
        self.assertEqual(by_id[p6]["imports"], [p3])

        # At the verified level nothing is solved: no verification records yet.
        self.assertEqual(bot.status("verified")["solved_roots"], [])

        # The ledger's manifests are what main alone gives back.
        ledger = bot.ledger()
        accepted = [e["decision"]["manifest"] for e in ledger
                    if e["event"] == "gate" and e["decision"]["decision"] == "accept"
                    and e["decision"]["manifest"]]
        self.assertEqual(accepted, s["contributions"])

        # A selection that picks the loop does not link; the default does.
        looped = shell.core({"op": "link", "contributions": s["contributions"],
                             "root": "Spec.PayAll", "selection": [["Spec.PayAll", p1], [w, p2]]})
        self.assertFalse(looped["ok"])
        self.assertFalse(bot.link("Spec.Pos")["ok"])
        link = bot.link("Spec.PayAll")
        self.assertTrue(link["ok"], link)
        self.assertEqual([(b["iface"], b["contrib"]) for b in link["bindings"]],
                         [(w, p3), ("Spec.PayAll", p1)])
        files = hub.files(self.main())
        self.assertIn(link["path"], files)
        self.assertIn("Link/C1.lean", files)
        self.assertEqual(link["strong"]["ran"], STRONG)

        # The link can be written again from the ledger's record of it alone.
        entry = [e for e in bot.ledger() if e["event"] == "link"][-1]
        again = shell.core({"op": "link", "contributions": bot.status()["contributions"],
                            "root": entry["root"], "revision": entry["revision"],
                            "selection": [[b["iface"], b["contrib"]] for b in entry["bindings"]]})
        self.assertEqual(again["text"].encode(), hub.read(self.main(), entry["path"]))

        if STRONG:
            # Lean's own judge accepted it, under every bundled kernel, so the
            # root and the two contributions it uses are verified. The loop
            # plan and the other roots are not.
            self.assertEqual(link["level"], "verified")
            self.assertEqual(sorted(f for f in files if f.startswith("verified/")),
                             sorted(["verified/R1.json", f"verified/P{p1}.json", f"verified/P{p3}.json"]))
            v = bot.status("verified")
            self.assertEqual(v["solved_roots"], ["Spec.PayAll"])
            self.assertEqual(sorted(c["id"] for c in v["contributions"] if c["verified"]), [p1, p3])
            # Anyone can run the judge again, from main alone and stock Lean.
            with tempfile.TemporaryDirectory() as tmp:
                hub.export(self.main(), Path(tmp))
                rc, out = shell.run_bounded(
                    ["lake", "comparator", "--config", "Link/R1.comparator.json", "--paranoid"],
                    Path(tmp), 900)
                self.assertEqual(rc, 0, out)
                self.assertIn("Your solution is okay!", out)

        # The link came with a program, generated from the checked terms.
        program = link["program"]
        self.assertTrue(program["ok"], program)
        for args, expect in ((["3", "4"], (0, "ok 3\n")), (["3", "4", "5"], (1, "err insufficient funds 3\n"))):
            r = subprocess.run([program["path"], *args], capture_output=True, text=True, timeout=60)
            self.assertEqual((r.returncode, r.stdout), expect)
        if STRONG:
            record = json.loads(hub.read(self.main(), "verified/R1.json"))
            self.assertEqual(record["program"]["sha256"], program["sha256"])

        # The linked root runs, and does what its specification says.
        with tempfile.TemporaryDirectory() as tmp:
            hub.export(self.main(), Path(tmp))
            (Path(tmp) / "Run.lean").write_text(
                "import Link.R1\n"
                "def render (r : EStateM.Result String Nat Unit) : String :=\n"
                "  match r with | .ok _ s => s!\"ok {s}\" | .error e s => s!\"err {e} {s}\"\n"
                "#eval render ((Link.R1.term.payAll [1, 2, 3]).run 10)\n"
                "#eval render ((Link.R1.term.payAll [1, 2, 30]).run 10)\n")
            ok, log = shell.build(Path(tmp), ["Link.R1"])
            self.assertTrue(ok, log)
            rc, out = shell.run_bounded(["lake", "env", "lean", "Run.lean"], Path(tmp), 300)
            self.assertEqual(out.split("\n")[:2], ['"ok 4"', '"err insufficient funds 7"'], out)

        # Excising the fill takes its importer with it, and the link.
        before = self.main()
        cut = bot.excise(p3, "strong tier rejected it (simulated)")
        self.assertEqual(sorted(cut["removed"]), [p3, p6])
        files = hub.files(self.main())
        self.assertNotIn(f"Contrib/P{p3}.lean", files)
        self.assertNotIn(f"Contrib/P{p6}.lean", files)
        self.assertFalse([f for f in files if f.startswith("Link/")])
        self.assertFalse([f for f in files if f.startswith("verified/R")])
        self.assertNotIn(f"verified/P{p3}.json", files)
        self.assertEqual(bot.status("verified")["solved_roots"], [])
        self.assertIn(f"Contrib/P{p1}.lean", files)
        s = bot.status()
        self.assertEqual(s["solved_roots"], ["Spec.MaxSpec"])
        self.assertIn(w, s["open"])
        self.assertEqual(hub.out("rev-parse", f"{self.main()}^"), before)

        # Somebody fills it again, and the root links again.
        self.merge("frank", lambda n: {f"Contrib/P{n}.lean": fill_in(FILL, n, W=p1)})
        self.assertTrue(bot.link("Spec.PayAll")["ok"])

        events = [e["event"] for e in bot.ledger()]
        self.assertEqual(events.count("merged"), 8)
        self.assertEqual(events.count("excised"), 1)
        self.assertTrue(chain_ok(bot.ledger_path))
        gate = next(e for e in bot.ledger() if e["event"] == "gate")
        self.assertEqual(gate["author"], "alice")
        self.assertTrue(all(len(c["blob"]) == 40 for c in gate["changes"]))


class Refutation(ProjectCase):
    def test_refuted_interface_and_dead_plan(self):
        bot = self.bot
        x = self.merge("alice", lambda n: {
            f"Iface/P{n}/Neg.lean": fill_in(NEG, n), f"Contrib/P{n}.lean": fill_in(NEG_PLAN, n)})
        neg = f"Iface.P{x}.Neg"
        self.assertIn(neg, bot.status()["open"])
        self.merge("bob", lambda n: {f"Contrib/P{n}.lean": fill_in(NEG_REFUTED, n, X=x)})
        s = bot.status()
        self.assertEqual(s["refuted"], [neg])
        self.assertEqual(s["dead"], [x])
        self.assertNotIn(neg, s["open"])
        self.assertIn("Spec.Pos", s["open"])
        self.assertFalse(s["alarm"])
        y = [k["id"] for k in bot.contributions()["contributions"] if k["provides"] == "False"][0]
        self.assertEqual(s["refutations"], {neg: [y]})
        # A refutation passes back. `Deep` is an interface `Neg` follows from, and a plan
        # needs it: while nothing says how `Deep` relates to `Neg`, it is open work.
        d = self.merge("carol", lambda n: {
            f"Iface/P{n}/Deep.lean": fill_in(DEEP, n), f"Contrib/P{n}.lean": fill_in(DEEP_PLAN, n, D=n)})
        deep = f"Iface.P{d}.Deep"
        s = bot.status()
        self.assertEqual((s["refuted"], s["dead"]), ([neg], [x]))
        self.assertIn(deep, s["open"])
        # Then `Deep → Neg` is merged. `Neg` is refuted, so `Deep` is, with no refutation
        # of its own; the plan that needs it is dead and it is no longer work.
        z = self.merge("dave", lambda n: {f"Contrib/P{n}.lean": fill_in(DEEP_TO_NEG, n, X=x, D=d)})
        s = bot.status()
        self.assertEqual(s["refuted"], [neg, deep])
        self.assertEqual(s["refutations"], {neg: [y], deep: [y, z]})
        self.assertEqual(s["dead"], [x, d, z])    # z too, as a plan: it can never solve `Neg`
        self.assertNotIn(deep, s["open"])
        self.assertIn("Spec.Pos", s["open"])
        self.assertFalse(s["alarm"])
        state = blueprint.state(bot)
        i = {k["name"]: k for k in state["interfaces"]}
        self.assertEqual((i[deep]["state"], i[deep]["refuted_by"], i[neg]["refuted_by"]), ("refuted", [y, z], [y]))
        self.assertIn(f"✗ refuted by P{y} through P{z}", blueprint.markdown(state))


class Races(ProjectCase):
    def test_main_moves_between_check_and_merge(self):
        hub, bot = self.hub, self.bot
        a, b = bot.open_pr("alice"), bot.open_pr("bob")
        base = self.main()
        ha = offer(hub, base, {f"Contrib/P{a}.lean": pos(a)})
        hb = offer(hub, base, {f"Lib/P{b}/Fold.lean": fill_in(FOLD, b)})
        fired = []

        def other_merge_lands(pr):
            if pr == a and not fired:
                fired.append(pr)
                self.assertEqual(bot.submit(b, hb)["decision"], "accept")

        bot.before_merge = other_merge_lands
        try:
            r = bot.submit(a, ha)
        finally:
            bot.before_merge = lambda pr: None
        self.assertEqual(r["decision"], "accept")
        raced = [e for e in bot.ledger() if e["event"] == "raced"]
        self.assertEqual([(e["pr"], e["base"]) for e in raced], [(a, base)])
        # It was checked again on the main that had moved, and merged onto that.
        b_merge = next(e["commit"] for e in bot.ledger() if e["event"] == "merged" and e["pr"] == b)
        self.assertEqual(r["base"], b_merge)
        self.assertEqual(hub.out("rev-parse", f"{r['commit']}^1"), b_merge)
        files = hub.files(self.main())
        self.assertIn(f"Contrib/P{a}.lean", files)
        self.assertIn(f"Lib/P{b}/Fold.lean", files)
        self.assertEqual(sum(1 for e in bot.ledger() if e["event"] == "gate" and e["pr"] == a), 2)

    def test_a_push_after_the_check_is_not_merged(self):
        hub, bot = self.hub, self.bot
        n = bot.open_pr("mallory")
        checked = offer(hub, self.main(), {f"Contrib/P{n}.lean": pos(n)})
        pushed = []

        def branch_moves(pr):
            # The contributor pushes again once the check has passed.
            pushed.append(offer(hub, checked, {"Spec/Pos.lean": "def Spec.Pos : Type := Nat\n"}))

        bot.before_merge = branch_moves
        try:
            r = bot.submit(n, checked)
        finally:
            bot.before_merge = lambda pr: None
        self.assertEqual(r["decision"], "accept")
        self.assertTrue(pushed)
        self.assertEqual(hub.out("rev-parse", f"{r['commit']}^2"), checked)
        self.assertEqual(hub.read(self.main(), "Spec/Pos.lean"),
                         (Path(__file__).parent / "toy/Spec/Pos.lean").read_bytes())
        # Offering the pushed commit under the same number is a new check, and fails it.
        again = bot.submit(n, pushed[0])
        self.assertEqual((again["decision"], again["code"]), ("refuse", "not_added"))

    def test_a_pull_request_from_an_old_main(self):
        hub, bot = self.hub, self.bot
        old = self.main()
        self.merge("alice", lambda n: {f"Lib/P{n}/Fold.lean": fill_in(FOLD, n)})
        n = bot.open_pr("bob")
        r = bot.submit(n, offer(hub, old, {f"Lib/P{n}/Fold.lean": fill_in(FOLD, n)}))
        self.assertEqual(r["decision"], "accept")
        self.assertNotEqual(r["base"], old)
        self.assertEqual(hub.out("rev-parse", f"{r['commit']}^2^"), old)


if __name__ == "__main__":
    unittest.main()
