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
from datetime import datetime, timezone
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
        # The work list in the order to take it: what can be solved directly first,
        # and a root that has a plan after what the plan needs.
        self.assertEqual(s["work"], ["Spec.MaxSpec", "Spec.Report", seed, "Spec.Pos"])
        self.assertEqual([(i[n]["rank"], i[n]["number"], i[n]["direct"], i[n]["score"], i[n]["via"]) for n in s["work"]],
                         [(1, 1, 1, 1, None), (2, 1, 1, 1, None), (3, 1, 1, 1, None), (4, 1, None, None, self.seed)])
        self.assertEqual((i["Spec.PayAll"]["number"], i["Spec.PayAll"]["rank"], i[neg]["number"]), (0, None, None))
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

    def test_5_claims(self):
        # A claim is a line in an open pull request's description or title.
        bot, seed = self.bot, f"Iface.P{self.seed}.Seed"
        hour = 3600.0
        t0 = 1_800_000_000.0

        def pull(n, user, body="", title="work", draft=True, age=0.0):
            at = datetime.fromtimestamp(t0 - age * hour, timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
            return {"number": n, "user": user, "title": title, "body": body, "draft": draft, "updated_at": at}

        pulls = [
            pull(101, "heidi", "I will try this.\r\nClaims: Spec.MaxSpec\r\n"),
            pull(102, "ivan", "- claims: `Spec.Report`\n- Claims: Spec.MaxSpec", draft=False),
            pull(103, "judy", "Claims: Spec.Report", age=80),                    # nothing for 80 hours
            pull(104, "mallory", "Claims: Spec.Nothing\nIt claims: Spec.Report is easy\nClaims: Spec.Report today"),
            pull(105, "niaj", None, title="Claims: Spec.Report"),
            pull(self.fill, "bob", "Claims: Spec.MaxSpec"),                     # already on main
            {"number": 106, "user": "olivia", "title": "Claims: Spec.Report", "updated_at": "some time"},
        ]
        s = blueprint.state(bot, "someone/project", pulls, now=t0)
        got = [(c["pr"], c["author"], c["interface"], c["draft"], c["expired"]) for c in s["claims"]]
        self.assertEqual(got, [
            (101, "heidi", "Spec.MaxSpec", True, False),
            (102, "ivan", "Spec.Report", False, False), (102, "ivan", "Spec.MaxSpec", False, False),
            (103, "judy", "Spec.Report", True, True),
            (105, "niaj", "Spec.Report", True, False)])
        i = {x["name"]: x for x in s["interfaces"]}
        self.assertEqual([c["pr"] for c in i["Spec.MaxSpec"]["claims"]], [101, 102])
        self.assertEqual([(c["pr"], c["expired"]) for c in i["Spec.Report"]["claims"]],
                         [(102, False), (103, True), (105, False)])
        self.assertNotIn("interface", i["Spec.Report"]["claims"][0])
        self.assertEqual(s["claim_ttl_hours"], 72)
        # A claim changes what is shown and the order of the work list, and nothing else:
        # what stands claimed counts as more work, so the unclaimed comes first.
        bare = blueprint.state(bot, "someone/project")
        self.assertIsNone(bare["claims"])
        self.assertEqual(bare["work"], ["Spec.MaxSpec", "Spec.Report"])
        self.assertEqual([(i[n]["number"], i[n]["score"]) for n in s["work"]], [(3, 3), (3, 3)])    # two claims each
        one = blueprint.state(bot, "someone/project", pulls[:1], now=t0)
        self.assertEqual(one["work"], ["Spec.Report", "Spec.MaxSpec"])
        ranking = ("claims", "rank", "number", "direct", "score", "via", "tried")
        self.assertEqual({k: v for k, v in s.items() if k not in ("claims", "interfaces", "work", "attention")},
                         {k: v for k, v in bare.items() if k not in ("claims", "interfaces", "work", "attention")})
        # What was tried before is known only with the pull requests, and nothing was yet.
        self.assertEqual((bare["attention"], i["Spec.Report"]["tried"]), (None, {"dropped": [103], "refusals": 0}))
        self.assertEqual(s["attention"], [])
        self.assertTrue(all(x["tried"] is None for x in bare["interfaces"]))
        self.assertEqual([{k: v for k, v in x.items() if k not in ranking} for x in s["interfaces"]],
                         [{k: v for k, v in x.items() if k not in ranking} for x in bare["interfaces"]])
        files = blueprint.render(s)
        self.assertEqual(json.loads(files["state.json"]), s)
        md = files["README.md"]
        self.assertIn("[#103](https://github.com/someone/project/pull/103) judy (lapsed)", md)
        self.assertIn("Spec.MaxSpec<br/>○ open, claimed", md)
        self.assertIn("Claims: <interface>", md)
        self.assertNotIn("were not read", md)
        self.assertIn("Claims were not read", blueprint.markdown(bare))
        self.assertNotIn("claimed", blueprint.diagram(bare))
        # An interface with only a lapsed claim is not shown as claimed.
        late = blueprint.state(bot, None, pulls, now=t0 + 100 * hour)
        self.assertTrue(all(c["expired"] for c in late["claims"]))
        self.assertNotIn("claimed", blueprint.diagram(late))
        self.assertEqual(late["work"], bare["work"])    # and counts for nothing in the order
        # The project says how long a claim stands.
        real = type(bot.hub).config
        with unittest.mock.patch.object(type(bot.hub), "config",
                                        lambda *a: {**real(*a), "coordination": {"claim_ttl_hours": 100}}):
            long = blueprint.state(bot, None, pulls, now=t0)
        self.assertEqual((long["claim_ttl_hours"], [c["expired"] for c in long["claims"]]), (100, [False] * 5))
        # And a maintainer's estimates: the work to solve an interface directly. A name that
        # is no interface is not read, nor a number that is no amount of work.
        with unittest.mock.patch.object(type(bot.hub), "config", lambda *a: {
                **real(*a), "coordination": {"claim_penalty": 0},
                "estimates": {"Spec.MaxSpec": 5, "Spec.Pos": 2, seed: 4, "Spec.Nothing": 1, "Spec.Report": 0}}):
            est = blueprint.state(bot, None, pulls, now=t0)
        self.assertEqual(est["estimates"], {"Spec.MaxSpec": 5, "Spec.Pos": 2, seed: 4})
        j = {x["name"]: x for x in est["interfaces"]}
        self.assertEqual(est["work"], ["Spec.Report", "Spec.MaxSpec"])
        self.assertEqual([(j[n]["number"], j[n]["direct"], j[n]["score"], j[n]["via"]) for n in est["work"]],
                         [(1, 1, 1, None), (5, 5, 5, None)])
        # The ledger: each claim once, and that it lapsed once.
        before = len(bot.ledger())
        blueprint.note_claims(bot, s)
        blueprint.note_claims(bot, s)
        new = [(e["event"], e["pr"], e["author"], e["interface"]) for e in bot.ledger()[before:]]
        self.assertEqual(new, [
            ("claim", 101, "heidi", "Spec.MaxSpec"), ("claim", 102, "ivan", "Spec.Report"),
            ("claim", 102, "ivan", "Spec.MaxSpec"), ("claim", 103, "judy", "Spec.Report"),
            ("claim_expired", 103, "judy", "Spec.Report"), ("claim", 105, "niaj", "Spec.Report")])
        blueprint.note_claims(bot, late)
        self.assertEqual([(e["event"], e["pr"]) for e in bot.ledger()[before + 6:]],
                         [("claim_expired", 101), ("claim_expired", 102), ("claim_expired", 102), ("claim_expired", 105)])
        blueprint.note_claims(bot, bare)    # claims not read: nothing to say
        self.assertEqual(len(bot.ledger()), before + 10)
        # What came of them. One was refused at the gate; then all the pull requests are
        # closed. Three claims dropped on one interface: it needs a second look.
        bot.open_pr("niaj", 105)
        self.assertEqual(bot.submit(105, self.hub.rev("refs/heads/main"))["decision"], "refuse")
        gone = blueprint.state(bot, "someone/project", [], now=t0)
        g = {x["name"]: x["tried"] for x in gone["interfaces"]}
        self.assertEqual(g["Spec.MaxSpec"], {"dropped": [101, 102], "refusals": 0})
        self.assertEqual(g["Spec.Report"], {"dropped": [102, 103, 105], "refusals": 1})
        self.assertEqual((gone["attention"], gone["attention_after"]), (["Spec.Report"], 3))
        self.assertEqual(gone["work"], bare["work"])           # it changes no order
        md = blueprint.markdown(gone)
        self.assertIn("⚠ 3 claims dropped", md)
        self.assertIn("it may be too large for one contribution", md)
        self.assertNotIn("⚠", blueprint.markdown(s))
        # A claim that stands is not dropped, and one that lapsed is.
        self.assertEqual({x["name"]: x["tried"]["dropped"] for x in
                          blueprint.state(bot, None, pulls, now=t0)["interfaces"] if x["tried"]["dropped"]},
                         {"Spec.Report": [103]})
        with unittest.mock.patch.object(type(bot.hub), "config",
                                        lambda *a: {**real(*a), "coordination": {"attention_after": 2}}):
            self.assertEqual(blueprint.state(bot, None, [], now=t0)["attention"], ["Spec.MaxSpec", "Spec.Report"])

    def test_6_claims_from_a_job(self):
        job = self.tmp / "job6"
        subprocess.run(["git", "clone", "-q", str(self.hub.path), str(job / "repo")], check=True)
        now = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        (job / "pulls.jsonl").write_text(json.dumps(
            {"number": 201, "user": "peggy", "title": "t", "body": "Claims: Spec.Report", "draft": True,
             "updated_at": now}) + "\n")
        args = ["blueprint", "--hub", str(job / "repo"), "--state", str(job / "state"), "--remote", "origin",
                "--state-branch", "state-of-claims", "--pulls", str(job / "pulls.jsonl")]
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(rave(args), 0)                    # only reading: nothing recorded
            self.assertEqual(rave(args + ["--publish"]), 0)
            self.assertEqual(rave(args + ["--publish"]), 0)
        there = json.loads(self.hub.read(self.hub.rev("refs/heads/state-of-claims"), "state.json"))
        self.assertEqual([(c["pr"], c["author"], c["interface"]) for c in there["claims"]],
                         [(201, "peggy", "Spec.Report")])
        entries = [json.loads(l) for l in self.hub.read(self.hub.rev("refs/heads/rave-ledger"), "ledger.jsonl").splitlines()]
        self.assertEqual([(e["pr"], e["interface"]) for e in entries if e["event"] == "claim" and e["pr"] == 201],
                         [(201, "Spec.Report")])


if __name__ == "__main__":
    unittest.main()
