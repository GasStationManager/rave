"""A contributor's side: in a clone of the project, see what is open, claim
it, check the files as the gate will, send them. The hosting service is
stood in for by a `gh` that hands out numbers and notes what it was asked."""

import contextlib
import io
import json
import os
import stat
import subprocess
import tempfile
import unittest
import unittest.mock
from pathlib import Path

from support import make_project
from sources import GOOD_TERM, pos
from rave import blueprint, shell
from rave.__main__ import main as rave
from rave.contribute import Clone
from rave.shell import ShellError

GH = """#!/usr/bin/env python3
import json, os, sys
log = os.environ["FAKE_GH"]
calls = json.load(open(log)) if os.path.exists(log) else []
calls.append(sys.argv[1:])
json.dump(calls, open(log, "w"))
if sys.argv[1:4] == ["api", "-X", "POST"] and sys.argv[4].endswith("/pulls"):
    print(40 + sum(1 for c in calls if c[:3] == ["api", "-X", "POST"]))
elif sys.argv[1:4] == ["api", "-X", "PATCH"]:
    pass
elif sys.argv[1] == "api" and any("/pulls?" in a for a in sys.argv):
    if "FAKE_GH_PULLS" not in os.environ:          # the list of pull requests
        sys.exit("gh: Resource not accessible by integration (HTTP 403)")
    if any("state=open" in a for a in sys.argv):
        print(open(os.environ["FAKE_GH_PULLS"]).read(), end="")
elif sys.argv[1] == "api" and sys.argv[2].startswith("repos/") and "--jq" in sys.argv:
    print("Claims: an interface")                  # a pull request's description
elif sys.argv[1:3] == ["pr", "ready"]:
    if os.environ.get("FAKE_GH_READY", "0") != "0":
        sys.exit("GraphQL: this endpoint is not available here")
else:
    sys.exit(1)
"""
URL = "https://git.example/someone/project.git"


class Contribute(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls._tmp = tempfile.TemporaryDirectory()
        cls.tmp = Path(cls._tmp.name)
        cls.hub, cls.bot = make_project(cls.tmp)
        # The clone knows the project by an address on a hosting service.
        cls.dir = cls.tmp / "clone"
        subprocess.run(["git", "clone", "-q", str(cls.hub.path), str(cls.dir)], check=True)
        for args in (["remote", "set-url", "origin", URL],
                     ["config", f"url.{cls.hub.path}.insteadOf", URL],
                     ["config", "user.name", "Carol"], ["config", "user.email", "carol@example.org"]):
            subprocess.run(["git", "-C", str(cls.dir), *args], check=True)
        (cls.tmp / "bin").mkdir()
        (cls.tmp / "bin" / "gh").write_text(GH)
        (cls.tmp / "bin" / "gh").chmod(0o755)
        cls.env = {"PATH": f"{cls.tmp / 'bin'}:{os.environ['PATH']}", "FAKE_GH": str(cls.tmp / "gh.json")}
        cls._old = {k: os.environ.get(k) for k in cls.env}
        os.environ.update(cls.env)

    @classmethod
    def tearDownClass(cls):
        for k, v in cls._old.items():
            os.environ.pop(k, None) if v is None else os.environ.update({k: v})
        cls._tmp.cleanup()

    def asked(self) -> list:
        return json.loads((self.tmp / "gh.json").read_text())

    def refs(self) -> str:
        """Everything of the clone a contributor would see change."""
        git = lambda *a: subprocess.run(["git", "-C", str(self.dir), *a], capture_output=True, check=True).stdout.decode()
        return git("for-each-ref", "refs/heads", "refs/tags") + git("rev-parse", "HEAD") + git("diff", "--cached")

    def run_cli(self, *args: str) -> tuple[int, str]:
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            rc = rave([args[0], "-C", str(self.dir), *args[1:]])
        return rc, out.getvalue()

    def test_1_what_is_open(self):
        rc, text = self.run_cli("work")
        self.assertEqual(rc, 0, text)
        for name in ("Spec.PayAll", "Spec.MaxSpec", "Spec.Pos", "Spec.Report"):
            self.assertIn(name, text)
        self.assertIn("ROOT: a positive number", text)
        self.assertIn("declared in Spec/Pos.lean", text)
        # Worked out here, the state has the claims only if the pull requests can be listed.
        # If they cannot, that is said, with the reason and where claims are to be seen.
        self.assertIn("CLAIMS WERE NOT READ: `gh` could not list the pull requests of someone/project: "
                      "gh: Resource not accessible by integration (HTTP 403)", text)
        self.assertIn("rave-state", text)
        (self.tmp / "pulls.jsonl").write_text(json.dumps(
            {"number": 7, "user": "erin", "title": "", "body": "Claims: Spec.MaxSpec", "draft": True,
             "updated_at": "2100-01-01T00:00:00Z", "state": "open"}) + "\n")
        os.environ["FAKE_GH_PULLS"] = str(self.tmp / "pulls.jsonl")
        try:
            rc, text = self.run_cli("work")
        finally:
            del os.environ["FAKE_GH_PULLS"]
        self.assertEqual(rc, 0, text)
        self.assertIn("claimed by #7 erin", text)
        self.assertNotIn("NOT READ", text)
        # The state the project publishes is used when it is of the same main.
        s = blueprint.state(self.bot, "someone/project", pulls=[
            {"number": 9, "user": "dave", "title": "", "body": "Claims: Spec.Report", "draft": True,
             "updated_at": "2100-01-01T00:00:00Z"}])
        blueprint.publish(self.hub, s)
        rc, text = self.run_cli("work")
        self.assertIn("claimed by #9 dave", text)
        # The pull requests could not be listed here: the page's claims, and it is said
        # that they are the page's and of when.
        self.assertIn("CLAIMS ARE AS THE PROJECT'S PAGE HAD THEM at 2", text)
        self.assertIn("HTTP 403", text)
        rc, text = self.run_cli("work", "--json")
        self.assertEqual(json.loads(text), s)
        # They can be listed: a claim opened since the page was written is shown, and
        # the state is what the project's job would write now.
        dave = {"number": 9, "user": "dave", "title": "", "body": "Claims: Spec.Report", "draft": True,
                "updated_at": "2100-01-01T00:00:00Z", "state": "open"}
        erin = {**dave, "number": 7, "user": "erin", "body": "Claims: Spec.MaxSpec"}
        (self.tmp / "pulls.jsonl").write_text(json.dumps(dave) + "\n" + json.dumps(erin) + "\n")
        os.environ["FAKE_GH_PULLS"] = str(self.tmp / "pulls.jsonl")
        try:
            rc, text = self.run_cli("work")
            self.assertIn("claimed by #9 dave", text)
            self.assertIn("claimed by #7 erin", text)
            self.assertNotIn("CLAIMS ARE AS", text)
            rc, text = self.run_cli("work", "--json")
            self.assertEqual(json.loads(text), blueprint.refresh(s, [dave, erin]))
            self.assertNotEqual(json.loads(text), s)
            # `claim` reads the same state, so it is told before it opens a second claim.
            found = next(i for i in Clone(self.dir).state()["interfaces"] if i["name"] == "Spec.MaxSpec")
            self.assertEqual([c["pr"] for c in found["claims"]], [7])
        finally:
            del os.environ["FAKE_GH_PULLS"]

    def test_2_claim_check_send(self):
        before = self.refs()
        rc, text = self.run_cli("claim", "Spec.Pos")
        self.assertEqual(rc, 0, text)
        n = 41
        self.assertIn(f"pull request {n} claims Spec.Pos", text)
        # A branch with nothing new on it, and a draft pull request that says what is claimed.
        branch = next(l.split("refs/heads/")[1] for l in self.hub.out("for-each-ref", "refs/heads").splitlines()
                      if "refs/heads/rave-Pos-" in l)
        main = self.hub.rev("refs/heads/main")
        self.assertEqual(self.hub.out("rev-parse", f"{branch}^"), main)
        self.assertEqual(self.hub.out("rev-parse", f"{branch}^{{tree}}"), self.hub.out("rev-parse", f"{main}^{{tree}}"))
        # (The last thing asked is a second look at the pull requests, once the claim is open.)
        self.assertIn("/pulls?state=open", self.asked()[-1][2])
        self.assertEqual([a for a in self.asked() if a[:3] == ["api", "-X", "POST"]][-1], [
            "api", "-X", "POST", "repos/someone/project/pulls", "-f", "title=Claim Spec.Pos",
            "-f", f"head=someone:{branch}", "-f", "base=main", "-f", "body=Claims: Spec.Pos",
            "-F", "draft=true", "--jq", ".number"])
        claims = blueprint.claims([{"number": n, "user": "carol", "title": "Claim Spec.Pos", "body": "Claims: Spec.Pos",
                                    "draft": True, "updated_at": "2100-01-01T00:00:00Z"}], ["Spec.Pos"], 0, 72)
        self.assertEqual([c["interface"] for c in claims], ["Spec.Pos"])
        # A file to start from, which the gate refuses as it stands.
        file = self.dir / "Contrib" / f"P{n}.lean"
        self.assertIn("def term : Spec.Pos := sorry", file.read_text())
        self.assertIn("public import Spec.Pos", file.read_text())
        rc, text = self.run_cli("check")
        self.assertEqual(rc, 1, text)
        self.assertIn(f"P{n}: refuse", text)
        rc, text = self.run_cli("send")
        self.assertEqual(rc, 1, text)
        self.assertIn("not sent", text)
        self.assertEqual(self.hub.out("rev-parse", f"{branch}^"), main)    # nothing pushed
        # With the term written, the gate accepts here, and the files are sent.
        file.write_text(pos(n))
        rc, text = self.run_cli("check")
        self.assertEqual(rc, 0, text)
        self.assertIn(f"P{n}: accept", text)
        self.assertIn("provides Spec.Pos", text)
        rc, text = self.run_cli("send")
        self.assertEqual(rc, 0, text)
        self.assertIn("marked ready for review", text)
        self.assertEqual(self.asked()[-1], ["pr", "ready", str(n), "--repo", "someone/project"])
        head = self.hub.rev(f"refs/heads/{branch}")
        self.assertEqual(self.hub.out("diff", "--name-only", main, head), f"Contrib/P{n}.lean")
        self.assertEqual(self.hub.out("log", "-1", "--format=%an|%s", head), f"Carol|P{n}: Spec.Pos")
        # Sending again pushes nothing new.
        rc, text = self.run_cli("send")
        self.assertEqual((rc, self.hub.rev(f"refs/heads/{branch}")), (0, head))
        # The clone is as it was but for the new file; the project's bot has the last word.
        self.assertEqual(self.refs(), before)
        self.bot.open_pr("carol", n)
        r = self.bot.submit(n, head)
        self.assertEqual(r["decision"], "accept", r)
        # Its number is on main now: nothing here is left to check.
        rc, text = self.run_cli("check")
        self.assertEqual(rc, 2, text)
        self.assertIn("no file Contrib/P<n>.lean here that main does not have", text)

    def test_3_a_plan_to_start_from(self):
        blueprint.publish(self.hub, blueprint.state(self.bot, "someone/project", pulls=[
            {"number": 9, "user": "dave", "title": "", "body": "Claims: Spec.Report", "draft": True,
             "updated_at": "2100-01-01T00:00:00Z"}]))
        rc, text = self.run_cli("claim", "Spec.Report", "--needs", "Lines", "Header")
        self.assertEqual(rc, 0, text)
        n = 42
        self.assertIn("already claimed by #9 dave; a claim blocks nobody", text)
        plan = (self.dir / "Contrib" / f"P{n}.lean").read_text()
        self.assertIn(f"def term (lines : Iface.P{n}.Lines) (header : Iface.P{n}.Header) : Spec.Report := sorry", plan)
        self.assertIn(f"public import Iface.P{n}.Header", plan)
        self.assertIn(f"@[expose] public def Lines : Type := sorry", (self.dir / "Iface" / f"P{n}" / "Lines.lean").read_text())
        rc, text = self.run_cli("check", "--pr", str(n))
        self.assertEqual(rc, 1, text)
        # What is there is kept: claiming again with the pull request's number writes nothing.
        (self.dir / "Contrib" / f"P{n}.lean").write_text("mine")
        rc, text = self.run_cli("claim", "Spec.Report", "--pr", str(n))
        self.assertEqual(rc, 0, text)
        self.assertNotIn("wrote", text)
        self.assertEqual((self.dir / "Contrib" / f"P{n}.lean").read_text(), "mine")
        (self.dir / "Contrib" / f"P{n}.lean").unlink()

    def test_4_what_is_refused_outright(self):
        for args, why in ((["claim", "Spec.Nothing"], "the project has no interface Spec.Nothing"),
                          (["claim", "Spec.Pos; rm -rf"], "not an interface's name"),
                          (["claim", "Spec.Report", "--needs", "two words"], "in one word"),
                          (["check", "--pr", "77"], "no file Contrib/P77.lean"),
                          (["send", "--pr", "77", "--unchecked"], "which branch")):
            rc, text = self.run_cli(*args)
            self.assertEqual(rc, 2, text)
            self.assertIn(why, text)
        # Marking ready can fail (no rights, no such command): the files are still sent, and it is said.
        n = 43
        rc, text = self.run_cli("claim", "Spec.MaxSpec")
        self.assertEqual(rc, 0, text)
        os.environ["FAKE_GH_READY"] = "1"
        try:
            rc, text = self.run_cli("send", "--pr", str(n), "--unchecked")
        finally:
            del os.environ["FAKE_GH_READY"]
        self.assertEqual(rc, 1, text)
        self.assertIn("NOT marked ready for review: GraphQL: this endpoint is not available here", text)
        self.assertIn("gate has NOT been asked yet", text)
        with self.assertRaises(ShellError):
            Clone(self.tmp)    # not a clone
        # rave itself not built: one line that says so and how to build it, and no traceback.
        (self.tmp / "nothing").mkdir()
        with unittest.mock.patch.dict(os.environ, {"RAVE_BIN": str(self.tmp / "nothing")}):
            rc, text = self.run_cli("work", "--fresh")
        self.assertEqual((rc, text.count("\n")), (2, 1), text)
        self.assertIn("rave: rave is not built: RAVE_BIN is", text)
        with unittest.mock.patch.dict(os.environ), unittest.mock.patch.object(shell, "HERE", self.tmp / "nothing"):
            os.environ.pop("RAVE_BIN", None)
            with self.assertRaisesRegex(ShellError, "rave is not built: run `lake build` in .*/nothing"):
                shell.core({"op": "config", "config": {}})


if __name__ == "__main__":
    unittest.main()
