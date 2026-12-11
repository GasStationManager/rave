"""The state of a project as one document, for people and for agents: what
it says of interfaces, plans and refutations, that it follows main, and how
it is kept on a branch."""

import contextlib
import io
import json
import subprocess
import tempfile
import unittest
import unittest.mock
from pathlib import Path

from support import make_project, offer
from sources import FILL, NEG, NEG_PLAN, NEG_REFUTED, PLAN, WITHDRAW, fill_in, pos
from test_records import SEED, seed_plan
from rave import blueprint
from rave.__main__ import main as rave
from rave.remote import RemoteHub

STATE = "refs/heads/rave-state"
SEED_PLAN = seed_plan("def term (s : Iface.P@S@.Seed) : Spec.Pos := ⟨s.val + 1, Nat.succ_pos _⟩")


class Blueprint(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._tmp = tempfile.TemporaryDirectory()
        cls.tmp = Path(cls._tmp.name)
        cls.hub, cls.bot = make_project(cls.tmp)
        m = cls.merge
        cls.plan = m("alice", lambda n: {f"Iface/P{n}/Withdraw.lean": fill_in(WITHDRAW, n),
                                         f"Contrib/P{n}.lean": fill_in(PLAN, n)})
        cls.fill = m("bob", lambda n: {f"Contrib/P{n}.lean": fill_in(FILL, n, W=cls.plan)})
        cls.neg = m("dave", lambda n: {f"Iface/P{n}/Neg.lean": fill_in(NEG, n),
                                       f"Contrib/P{n}.lean": fill_in(NEG_PLAN, n)})
        cls.refutation = m("erin", lambda n: {f"Contrib/P{n}.lean": fill_in(NEG_REFUTED, n, X=cls.neg)})
        cls.seed = m("frank", lambda n: {f"Iface/P{n}/Seed.lean": fill_in(SEED, n),
                                         f"Contrib/P{n}.lean": fill_in(SEED_PLAN, n, S=n)})

    @classmethod
    def tearDownClass(cls):
        cls._tmp.cleanup()

    @classmethod
    def merge(cls, author: str, files) -> int:
        n = cls.bot.open_pr(author)
        r = cls.bot.submit(n, offer(cls.hub, cls.hub.rev("refs/heads/main"), files(n)))
        assert r["decision"] == "accept", r
        return n

    def test_1_what_the_state_says(self):
        s = blueprint.state(self.bot, "someone/project")
        i = {x["name"]: x for x in s["interfaces"]}
        k = {x["id"]: x for x in s["contributions"]}
        w, neg, seed = f"Iface.P{self.plan}.Withdraw", f"Iface.P{self.neg}.Neg", f"Iface.P{self.seed}.Seed"
        self.assertEqual({n: x["state"] for n, x in i.items()}, {
            "Spec.PayAll": "solved", "Spec.MaxSpec": "open", "Spec.Pos": "open", "Spec.Report": "open",
            w: "solved", neg: "refuted", seed: "open"})
        self.assertEqual(s["work"], ["Spec.MaxSpec", "Spec.Pos", "Spec.Report", seed])
        self.assertEqual([x["name"] for x in s["interfaces"] if x["root"]], s["roots"])
        # Who gives what, and who needs it.
        self.assertEqual((i["Spec.PayAll"]["solved_by"], i["Spec.PayAll"]["plans"]), (self.plan, [self.plan]))
        self.assertEqual((i[w]["fills"], i[w]["required_by"], i[w]["pr"]), ([self.fill], [self.plan], self.plan))
        self.assertEqual(i[neg]["refuted_by"], [self.refutation])
        self.assertEqual(i["Spec.Pos"]["plans"], [self.neg, self.seed])
        self.assertEqual({n: (x["kind"], x["dead"], x["author"]) for n, x in k.items()}, {
            self.plan: ("plan", False, "alice"), self.fill: ("fill", False, "bob"),
            self.neg: ("plan", True, "dave"), self.refutation: ("refutation", False, "erin"),
            self.seed: ("plan", False, "frank")})
        # What an interface asks for, where it is declared, and its text.
        self.assertEqual(i[w]["path"], f"Iface/P{self.plan}/Withdraw.lean")
        self.assertIn("Take an amount out of the balance", i[w]["doc"])
        self.assertIn("structure Withdraw", i[w]["source"])
        self.assertEqual(i["Spec.MaxSpec"]["path"], "Spec/Max.lean")    # not where its name suggests
        self.assertTrue(i["Spec.Pos"]["doc"].startswith("ROOT: a positive number"))
        # The same main gives the same document.
        self.assertEqual(blueprint.render(s), blueprint.render(blueprint.state(self.bot, "someone/project")))

    def test_2_the_three_files(self):
        s = blueprint.state(self.bot, "someone/project")
        files = blueprint.render(s)
        self.assertEqual(sorted(files), sorted(blueprint.FILES))
        self.assertEqual(json.loads(files["state.json"]), s)
        md = files["README.md"]
        for name in [x["name"] for x in s["interfaces"]]:
            self.assertIn(name, md)
        self.assertIn("```mermaid\nflowchart TD", md)
        self.assertIn(f"p{self.neg}((\"P{self.neg} dead\"))", md)
        self.assertIn(f"https://github.com/someone/project/blob/{s['main']}/Spec/Pos.lean", md)
        self.assertIn(f"https://github.com/someone/project/pull/{self.seed}", md)
        page = files["index.html"]
        self.assertNotIn("/*STATE*/null", page)
        embedded = page.split("const S = ", 1)[1].split(";\nconst SHOWN", 1)[0]
        self.assertEqual(json.loads(embedded), s)
        self.assertNotIn("http://", page.replace("http://www.w3.org/2000/svg", ""))    # nothing to fetch
        # Without a repository there are no links, and the page still stands.
        bare = blueprint.render(blueprint.state(self.bot))
        self.assertNotIn("github.com", bare["README.md"])
        # A large project's diagram keeps to what is needed.
        with unittest.mock.patch.object(blueprint, "DIAGRAM_NODES", 3):
            cut = blueprint.diagram(s)
        self.assertNotIn("Neg", cut)
        self.assertIn("Seed", cut)
        self.assertIn("too large for one diagram", cut)

    def test_3_kept_on_a_branch_that_follows_main(self):
        hub = self.hub
        old = blueprint.state(self.bot)
        first = blueprint.publish(hub, old, STATE)
        self.assertEqual(sorted(hub.files(first)), sorted(blueprint.FILES))
        self.assertEqual(json.loads(hub.read(first, "state.json")), old)
        self.assertEqual(hub.out("merge-base", first, "refs/heads/main", check=False), "")    # no shared history
        self.assertIsNone(blueprint.publish(hub, old, STATE))    # nothing new
        # A fill for Spec.Pos: the plan through Seed is no longer needed.
        direct = self.merge("grace", lambda n: {f"Contrib/P{n}.lean": pos(n)})
        new = blueprint.state(self.bot)
        i = {x["name"]: x for x in new["interfaces"]}
        self.assertEqual((i["Spec.Pos"]["state"], i["Spec.Pos"]["solved_by"]), ("solved", direct))
        self.assertEqual(i[f"Iface.P{self.seed}.Seed"]["state"], "idle")
        self.assertNotIn(f"Iface.P{self.seed}.Seed", new["work"])
        second = blueprint.publish(hub, new, STATE)
        self.assertEqual(hub.out("rev-parse", f"{second}^"), first)
        # A job that read an older main does not put the branch back.
        self.assertIsNone(blueprint.publish(hub, old, STATE))
        self.assertEqual(hub.rev(STATE), second)

    def test_4_from_a_job(self):
        # A clone, the shared repository as its remote: the command publishes there.
        job = self.tmp / "job"
        subprocess.run(["git", "clone", "-q", str(self.hub.path), str(job / "repo")], check=True)
        args = ["blueprint", "--hub", str(job / "repo"), "--state", str(job / "state"), "--remote", "origin",
                "--publish", "--state-branch", "state-of-job", "--repository", "someone/project", "--out", str(job / "out")]
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(rave(args), 0)
        self.assertIn("put on state-of-job", out.getvalue())
        there = self.hub.rev("refs/heads/state-of-job")
        self.assertEqual(json.loads(self.hub.read(there, "state.json"))["main"], self.hub.rev("refs/heads/main"))
        self.assertEqual(self.hub.read(there, "README.md").decode(), (job / "out" / "README.md").read_text())
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(rave(args), 0)
        self.assertIn("state-of-job is up to date", out.getvalue())
        self.assertEqual(self.hub.rev("refs/heads/state-of-job"), there)


if __name__ == "__main__":
    unittest.main()
