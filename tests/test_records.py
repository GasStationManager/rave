"""What a link records and for whom, and how the records fare when links are
removed, when the judge fails, and when two things happen at once."""

import json
import shutil
import threading
import unittest
from pathlib import Path
from unittest import mock

from support import ProjectCase, chain_ok
from sources import FILL, FOLD, MAX, PLAN, REUSE, WITHDRAW, fill_in
from rave import shell
from rave.bot import Bot
from rave.shell import ShellError

STRONG = shutil.which("bwrap") is not None

# A fill of Withdraw that imports another fill and makes no use of it.
UNUSED = FILL.replace("public import Iface.P@W@.Withdraw",
                      "public import Iface.P@W@.Withdraw\npublic import Contrib.P@F@")

SEED = """module
namespace Iface.P@N@
/-- A positive number to start from. -/
@[expose] public def Seed : Type := { n : Nat // 0 < n }
end Iface.P@N@
"""

SEED_FILL = """module
public import Iface.P@S@.Seed
public section
namespace Contrib.P@N@
def term : Iface.P@S@.Seed := ⟨2, by decide⟩
end Contrib.P@N@
"""

#: Ways to write that a plan takes its requirement, other than `(s : Seed)`.
BINDERS = {
    "implicit": "def term {s : Iface.P@S@.Seed} : Spec.Pos := ⟨s.val + 1, Nat.succ_pos _⟩",
    "strict implicit": "def term ⦃s : Iface.P@S@.Seed⦄ : Spec.Pos := ⟨s.val + 1, Nat.succ_pos _⟩",
    "instance": "set_option checkBinderAnnotations false in\n"
                "def term [s : Iface.P@S@.Seed] : Spec.Pos := ⟨s.val + 1, Nat.succ_pos _⟩",
    "mixed": "def term {s : Iface.P@S@.Seed} (t : Iface.P@S@.Seed) ⦃u : Iface.P@S@.Seed⦄ : Spec.Pos :=\n"
             "  ⟨s.val + t.val + u.val, Nat.add_pos_right _ u.property⟩",
}


def seed_plan(body: str) -> str:
    return ("module\npublic import Spec.Pos\npublic import Iface.P@S@.Seed\npublic section\n"
            f"namespace Contrib.P@N@\n{body}\nend Contrib.P@N@\n")


class Records(ProjectCase):
    @classmethod
    def prepare(cls):
        cls.p1 = cls.merge("alice", lambda n: {
            f"Iface/P{n}/Withdraw.lean": fill_in(WITHDRAW, n),
            f"Contrib/P{n}.lean": fill_in(PLAN, n)})
        cls.w = f"Iface.P{cls.p1}.Withdraw"
        cls.fill = cls.merge("bob", lambda n: {f"Contrib/P{n}.lean": fill_in(FILL, n, W=cls.p1)})
        cls.reuse = cls.merge("dave", lambda n: {
            f"Contrib/P{n}.lean": fill_in(REUSE, n, W=cls.p1, F=cls.fill)})
        cls.unused = cls.merge("erin", lambda n: {
            f"Contrib/P{n}.lean": fill_in(UNUSED, n, W=cls.p1, F=cls.fill)})
        cls.lib = cls.merge("carol", lambda n: {f"Lib/P{n}/Fold.lean": fill_in(FOLD, n)})
        cls.max = cls.merge("carol", lambda n: {f"Contrib/P{n}.lean": fill_in(MAX, n, L=cls.lib)})

    def pay_all(self, withdraw: int) -> dict:
        return self.bot.link("Spec.PayAll", selection=[["Spec.PayAll", self.p1], [self.w, withdraw]])

    def records(self) -> dict[str, dict]:
        main = self.main()
        return {f: json.loads(self.hub.read(main, f)) for f in self.hub.files(main)
                if f.startswith("verified/")}

    def test_records(self):
        hub, bot = self.hub, self.bot
        p1, fill, reuse, unused = self.p1, self.fill, self.reuse, self.unused

        # A link covers the contributions whose terms the judged term is made
        # of: the two it names, and the fill that one of them is built on.
        a = self.pay_all(reuse)
        self.assertTrue(a["ok"], a)
        self.assertEqual(a["revision"], 1)
        self.assertEqual(sorted(b["contrib"] for b in a["bindings"]), [p1, reuse])
        self.assertEqual(a["covers"], sorted([p1, fill, reuse]))
        # An import that is not used earns nothing.
        b = self.pay_all(unused)
        self.assertTrue(b["ok"], b)
        self.assertEqual(b["revision"], 2)
        self.assertEqual(b["covers"], sorted([p1, unused]))
        c = bot.link("Spec.MaxSpec")
        self.assertTrue(c["ok"], c)
        self.assertEqual((c["revision"], c["covers"]), (3, [self.max]))
        self.assertEqual(a["strong"]["outcome"], "accepted" if STRONG else "unavailable")
        if not STRONG:
            self.assertEqual(self.records(), {})
            return

        before = self.records()
        self.assertEqual(sorted(before), sorted(
            [f"verified/R{k}.json" for k in (1, 2, 3)]
            + [f"verified/P{n}.json" for n in (p1, fill, reuse, unused, self.max)]))
        # Each contribution's record says in full what was judged.
        for n, k in ((fill, 1), (reuse, 1), (unused, 2), (p1, 2), (self.max, 3)):
            r = before[f"verified/P{n}.json"]
            self.assertEqual(r["covered_by"], f"R{k}")
            self.assertEqual(r["revision"], k)
            self.assertIn(n, r["covers"])
            for key in ("root", "bindings", "commit", "toolchain", "checker", "config"):
                self.assertEqual(r[key], before[f"verified/R{k}.json"][key])
        self.assertEqual(sorted(x["id"] for x in bot.status("verified")["contributions"] if x["verified"]),
                         sorted([p1, fill, reuse, unused, self.max]))

        # Take one contribution out. The links go, and its record; the other
        # records stay as they were, and each still names one link in main's
        # history.
        programs = {k: shell.digest(bot.state / "programs" / f"R{k}" / "program") for k in (1, 2)}
        cut = bot.excise(unused, "withdrawn")
        self.assertEqual(cut["removed"], [unused])
        after = self.records()
        self.assertEqual(after, {f: r for f, r in before.items()
                                 if f.startswith("verified/P") and f != f"verified/P{unused}.json"})
        self.assertFalse([f for f in hub.files(self.main()) if f.startswith("Link/")])
        for r in after.values():
            made = hub.out("log", "--format=%H", "--diff-filter=A", self.main(), "--",
                           f"Link/R{r['revision']}.lean").split()
            self.assertEqual(len(made), 1)
            self.assertEqual(hub.out("rev-parse", f"{made[0]}^"), r["commit"])
            self.assertEqual(json.loads(hub.read(made[0], f"verified/R{r['revision']}.json"))["bindings"],
                             r["bindings"])
        self.assertEqual(sorted(x["id"] for x in bot.status("verified")["contributions"] if x["verified"]),
                         sorted([p1, fill, reuse, self.max]))

        # Linking again takes numbers no link has had.
        d = bot.link("Spec.MaxSpec")
        e = self.pay_all(fill)
        self.assertEqual((d["revision"], e["revision"]), (4, 5))
        self.assertEqual(e["covers"], sorted([p1, fill]))
        now = self.records()
        self.assertEqual(now[f"verified/P{self.max}.json"]["covered_by"], "R4")
        self.assertEqual(now[f"verified/P{fill}.json"]["covered_by"], "R5")
        self.assertEqual(now[f"verified/P{reuse}.json"], before[f"verified/P{reuse}.json"])
        # The programs of the links that are gone are as they were.
        self.assertEqual({k: shell.digest(bot.state / "programs" / f"R{k}" / "program") for k in (1, 2)},
                         programs)

        # Building a link's program again does not touch the one it made.
        made = bot.state / "programs" / "R5" / "program"
        digest = shell.digest(made)
        again = bot.program(5)
        self.assertTrue(again["ok"], again)
        self.assertEqual(set(again["same"].values()), {True})
        self.assertEqual(shell.digest(made), digest)
        self.assertEqual(Path(again["path"]), bot.state / "rebuilt" / "R5" / "program")


class Judge(ProjectCase):
    """What a link does when the judge gives no verdict, and when it loses
    the race for main."""

    @classmethod
    def prepare(cls):
        cls.p1 = cls.merge("alice", lambda n: {
            f"Iface/P{n}/Withdraw.lean": fill_in(WITHDRAW, n),
            f"Contrib/P{n}.lean": fill_in(PLAN, n)})
        cls.fill = cls.merge("bob", lambda n: {f"Contrib/P{n}.lean": fill_in(FILL, n, W=cls.p1)})

    def nothing_published(self, start: str):
        self.assertEqual(self.main(), start)
        self.assertFalse((self.bot.state / "programs").exists())

    def test_a_judge_that_fails_is_not_a_judge_that_is_absent(self):
        bot, start = self.bot, self.main()
        for said in (("error", "timed out"), ("rejected", "no")):
            with self.subTest(said[0]), mock.patch.object(shell, "strong_check", return_value=said):
                r = bot.link("Spec.PayAll")
                self.assertFalse(r["ok"])
                self.assertEqual(r["code"], {"error": "strong_error", "rejected": "strong_rejected"}[said[0]])
                self.assertIsNone(r["program"])
                self.nothing_published(start)
                entry = bot.ledger()[-1]
                self.assertEqual((entry["event"], entry["ok"], entry["strong"]["outcome"]),
                                 ("link", False, said[0]))
        # Only where the judge cannot run at all is a link made without it,
        # and then with no record.
        with mock.patch.object(shell, "strong_check", return_value=("unavailable", "no sandbox")):
            r = bot.link("Spec.PayAll")
        self.assertTrue(r["ok"], r)
        self.assertEqual((r["level"], r["records"], r["strong"]["ran"]), ("compiled", [], False))
        self.assertFalse([f for f in self.hub.files(self.main()) if f.startswith("verified/")])

    @unittest.skipUnless(STRONG, "lake comparator needs bwrap")
    def test_a_judge_stopped_at_the_time_limit_gave_no_verdict(self):
        tdir = self.bot._trusted(self.main(), self.hub.files(self.main()))
        self.assertEqual(shell.strong_check(tdir, "Link/R1.comparator.json", True, timeout=0.05)[0], "error")

    def test_losing_the_race_for_main_publishes_nothing(self):
        hub, bot = self.hub, Bot(self.hub.path, Path(self._tmp.name) / "another-state")
        start = self.main()
        with mock.patch.object(hub, "cas", return_value=False), mock.patch.object(bot.hub, "cas", return_value=False):
            with self.assertRaises(ShellError):
                bot.link("Spec.PayAll")
        self.assertEqual(self.main(), start)
        self.assertFalse((bot.state / "programs").exists())
        self.assertEqual([p for p in bot.work.iterdir()], [])


class Binders(ProjectCase):
    def test_a_plan_links_however_its_binders_are_written(self):
        hub, bot = self.hub, self.bot
        s = self.merge("alice", lambda n: {f"Iface/P{n}/Seed.lean": fill_in(SEED, n)})
        seed = f"Iface.P{s}.Seed"
        fill = self.merge("bob", lambda n: {f"Contrib/P{n}.lean": fill_in(SEED_FILL, n, S=s)})
        for name, body in BINDERS.items():
            with self.subTest(name):
                plan = self.merge("carol", lambda n: {f"Contrib/P{n}.lean": fill_in(seed_plan(body), n, S=s)})
                manifest = next(c for c in bot.status()["contributions"] if c["id"] == plan)
                self.assertEqual(set(manifest["requires"]), {seed})
                link = bot.link("Spec.Pos", selection=[["Spec.Pos", plan], [seed, fill]])
                self.assertTrue(link["ok"], link)
                self.assertIn(f"@Contrib.P{plan}.term", link["text"])
                if STRONG:
                    self.assertEqual(link["strong"]["outcome"], "accepted")
                    self.assertEqual(link["covers"], sorted([fill, plan]))


class Together(ProjectCase):
    def test_pull_request_numbers_handed_out_at_once_are_distinct(self):
        state = self.bot.state
        got, each, bots = [], 6, 8

        def open_some(i: int):
            bot = Bot(self.hub.path, state)
            for _ in range(each):
                got.append(bot.open_pr(f"author {i}"))

        threads = [threading.Thread(target=open_some, args=(i,)) for i in range(bots)]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        self.assertEqual(sorted(got), list(range(1, each * bots + 1)))
        self.assertTrue(chain_ok(self.bot.ledger_path))
        opened = [e["pr"] for e in self.bot.ledger() if e["event"] == "opened"]
        self.assertEqual(opened, list(range(1, each * bots + 1)))


if __name__ == "__main__":
    unittest.main()
