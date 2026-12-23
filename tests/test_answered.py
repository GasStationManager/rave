"""Two events of one pull request can each start a job that ends up gating
the same commit: a push and a marking ready close together, or a push while
an earlier job was starting. The second job finds its answer in the ledger.
And a state for an older main is not put over one for a newer main, also by
a job whose clone has not seen the newer main."""

import contextlib
import io
import json
import shutil
import os
import subprocess
import tempfile
import unittest
from datetime import datetime, timedelta, timezone
from pathlib import Path

from support import ProjectCase, offer
from sources import pos
from rave import blueprint, shell
from rave.__main__ import main as rave
from rave.remote import RemoteHub

at = lambda seconds: (datetime.now(timezone.utc) + timedelta(seconds=seconds)).strftime("%Y-%m-%dT%H:%M:%SZ")


class Answered(ProjectCase):
    def gates(self) -> int:
        return sum(1 for e in self.bot.ledger() if e["event"] == "gate")

    def test_1_a_second_job_for_the_same_commit(self):
        bot, before = self.bot, at(-60)
        # A contribution the gate refuses: its term is not of the interface's type.
        n = bot.open_pr("mallory")
        bad = offer(self.hub, self.main(), {f"Contrib/P{n}.lean": pos(n, "def term : Nat := 1")})
        first = bot.submit(n, bad, since=before)
        self.assertEqual(first["decision"], "refuse")
        k = self.gates()
        # A second job, for an event from before that judgement: same commit, same main.
        again = bot.submit(n, bad, since=before)
        self.assertEqual((again["decision"], again["was"], again["event"]), ("answered", "refuse", "gate"))
        self.assertEqual(self.gates(), k)
        # An event after the judgement asks again (marked ready once more), and is gated.
        self.assertEqual(bot.submit(n, bad, since=at(60))["decision"], "refuse")
        self.assertEqual(self.gates(), k + 1)
        # So is a job that names no event, and a check that merges nothing.
        self.assertEqual(bot.submit(n, bad)["decision"], "refuse")
        self.assertEqual(bot.submit(n, bad, dry_run=True, since=before)["decision"], "refuse")
        # Another commit of the same pull request is another question.
        good = offer(self.hub, self.main(), {f"Contrib/P{n}.lean": pos(n)})
        merged = bot.submit(n, good, since=before)
        self.assertEqual(merged["decision"], "accept")
        # Main has moved. The refused commit, asked about again by an old event, is judged
        # on the new main; the merged one is answered whatever the event's time.
        k = self.gates()
        self.assertEqual(bot.submit(n, bad, since=before)["decision"], "refuse")
        self.assertEqual(self.gates(), k + 1)
        late = bot.submit(n, good, since=at(60))
        self.assertEqual((late["decision"], late["was"], late["event"]), ("answered", "accept", "merged"))
        self.assertEqual(self.gates(), k + 1)
        # From the command line: said in a line, and not a failure.
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            rc = rave(["submit", "--hub", str(self.hub.path), "--state", str(bot.state), "--pr", str(n),
                       "--head", good, "--since", at(60)])
        self.assertEqual(rc, 0, out.getvalue())
        self.assertIn("answered already by ledger entry", out.getvalue())

    def test_3_a_build_that_fails_says_where(self):
        # The end of a build's log is often the middle of a goal. The result has the
        # first errors with their places, and the whole log is kept in a file.
        bot = self.bot
        n = bot.open_pr("mallory")
        long_goal = "example : " + " ∧ ".join(f"x{i} = {i}" for i in range(400)) + " := by intro"
        text = pos(n, "def term : Spec.Pos := ⟨1, by decide⟩\ntheorem wrong : (1 : Nat) = 2 := rfl\n" + long_goal)
        r = bot.submit(n, offer(self.hub, self.main(), {f"Contrib/P{n}.lean": text}), dry_run=True)
        self.assertEqual((r["decision"], r["build"]["ok"]), ("refuse", False), r)
        first = r["build"]["errors"][0]
        self.assertRegex(first, rf"Contrib/P{n}\.lean:\d+:\d+: ")
        whole = Path(r["build"]["log_file"]).read_text()
        self.assertIn(first.splitlines()[0], whole)
        self.assertTrue(whole.endswith(r["build"]["log_tail"]))
        # A log whose end is one long goal: the errors are found above the cut.
        self.assertIn("Some required targets", whole)
        log = whole.replace("Some required targets", "x : Nat\n" * 2000 + "Some required targets")
        self.assertNotIn(first.splitlines()[0], log[-2000:])
        self.assertEqual(shell.first_errors(log)[0].splitlines()[0], first.splitlines()[0])
        self.assertLessEqual(len(shell.first_errors(log)), 3)
        self.assertTrue(all(len(e) <= 604 for e in shell.first_errors(log)))
        kept = bot.ledger()[-1]
        self.assertEqual((kept["event"], kept["build"]["errors"]), ("gate", r["build"]["errors"]))
        self.assertNotIn("log_file", kept["build"])
        from rave.contribute import show_check
        shown = show_check(r)
        self.assertLess(shown.index("The first errors of the build"), shown.index("The end of the build's log"))
        self.assertIn(f"The whole log: {r['build']['log_file']}", shown)

    def test_2_a_state_from_before_a_merge(self):
        hub, tmp = self.hub, Path(self._tmp.name)
        state, main = "refs/heads/state-of-two-jobs", "refs/heads/main"
        old = blueprint.state(self.bot)
        # A job starts: its clone has main as it is now.
        subprocess.run(["git", "clone", "-q", str(hub.path), str(tmp / "job")], check=True)
        job = RemoteHub(tmp / "job")
        # Meanwhile another job merges a contribution and publishes the state of the new main.
        self.merge("grace", lambda n: {f"Contrib/P{n}.lean": pos(n, "def term : Spec.Pos := ⟨2, by decide⟩")})
        new = blueprint.state(self.bot)
        there = blueprint.publish(hub, new, state)
        self.assertNotEqual(new["main"], old["main"])
        self.assertNotEqual(job.git("cat-file", "-e", new["main"], check=False).returncode, 0)   # unknown to the job
        # The first job is slower. Its state is of the older main: it is not written.
        self.assertIsNone(blueprint.publish(job, old, state))
        self.assertEqual(hub.rev(state), there)
        self.assertEqual(json.loads(hub.read(there, "state.json"))["main"], new["main"])
        # A state of the newer main from a job's clone is written as before.
        subprocess.run(["git", "clone", "-q", str(hub.path), str(tmp / "job2")], check=True)
        newer = {**new, "claims": []}
        self.assertIsNotNone(blueprint.publish(RemoteHub(tmp / "job2"), newer, state))


FAKE_RAVE = """import json, os, sys
with open(os.environ["FAKE_LOG"], "a") as f:
    f.write(json.dumps(sys.argv[1:]) + "\\n")
print(json.dumps({"decision": os.environ.get("FAKE_DECISION", "refuse"), "by": 5, "was": "refuse",
                  "reasons": [{"code": "check_running", "check": "screen"}],
                  "repeat": os.environ.get("FAKE_REPEAT") == "1"}))
sys.exit(0 if os.environ.get("FAKE_DECISION") in ("accept", "answered", "held", "idle") else 1)
"""


class ActionGate(unittest.TestCase):
    """The gate branch of the action's script, run as the job runs it, with a
    stand-in for rave: which commit it asks to have gated, and when it asks
    for none."""

    @classmethod
    def setUpClass(cls):
        cls._tmp = tempfile.TemporaryDirectory()
        cls.tmp = tmp = Path(cls._tmp.name)
        lines = (Path(__file__).parent.parent / "action.yml").read_text().splitlines()
        start = lines.index("      run: |", lines.index("    - name: Run")) + 1
        end = next(i for i in range(start, len(lines)) if lines[i].startswith("    - name:"))
        (tmp / "run.sh").write_text("\n".join(l[8:] for l in lines[start:end]) + "\n")
        (tmp / "action" / "rave").mkdir(parents=True)
        (tmp / "action" / "rave" / "__main__.py").write_text(FAKE_RAVE)
        (tmp / "action" / ".github").mkdir()
        shutil.copy(Path(__file__).parent.parent / ".github" / "report.py", tmp / "action" / ".github")
        git = lambda *a: subprocess.run(["git", *a], check=True, capture_output=True).stdout.decode().strip()
        git("init", "-q", "--bare", "-b", "main", str(tmp / "origin.git"))
        git("clone", "-q", str(tmp / "origin.git"), str(tmp / "hub"))
        c = lambda *a: git("-C", str(tmp / "hub"), "-c", "user.name=t", "-c", "user.email=t@example.org", *a)
        c("commit", "-q", "--allow-empty", "-m", "one"); cls.one = c("rev-parse", "HEAD")
        c("commit", "-q", "--allow-empty", "-m", "two"); cls.two = c("rev-parse", "HEAD")
        c("push", "-q", "origin", f"{cls.two}:refs/pull/7/head")
        c("push", "-q", "origin", f"{cls.two}:refs/pull/8/head")     # a second pull request at the same commit
        c("push", "-q", "origin", f"{cls.one}:refs/pull/9/head")

    @classmethod
    def tearDownClass(cls):
        cls._tmp.cleanup()

    def job(self, head: str, **env: str) -> tuple[int, str, list[list[str]]]:
        log = self.tmp / "log"
        log.unlink(missing_ok=True)
        (self.tmp / "output").write_text("")
        r = subprocess.run(["bash", str(self.tmp / "run.sh")], capture_output=True, text=True, env={
            **os.environ, "COMMAND": "gate", "HUB": str(self.tmp / "hub"), "PR": "7", "AUTHOR": "carol", "HEAD": head,
            "RUNNER_TEMP": str(self.tmp), "GITHUB_ACTION_PATH": str(self.tmp / "action"), "STATE_BRANCH": "",
            "GITHUB_OUTPUT": str(self.tmp / "output"), "GITHUB_STEP_SUMMARY": str(self.tmp / "summary"),
            "COMMENT": "false", "FAKE_LOG": str(log), "DEPS": "", **env})
        asked = [json.loads(l) for l in log.read_text().splitlines()] if log.exists() else []
        return r.returncode, r.stdout + r.stderr, [a for a in asked if a[:1] == ["submit"]]

    def flag(self, call: list[str], name: str) -> str | None:
        return call[call.index(name) + 1] if name in call else None

    def test_which_commit_is_gated(self):
        one, two, when = self.one, self.two, "2027-01-15T08:00:00Z"
        ready = {"NOW_STATE": "open", "NOW_DRAFT": "false", "SINCE": when}
        # The event names the pull request's head, and the service says it is ready: gated.
        rc, text, asked = self.job(two, **ready)
        self.assertEqual((rc, len(asked)), (1, 1), text)
        self.assertEqual((self.flag(asked[0], "--head"), self.flag(asked[0], "--since")), (two, when))
        self.assertIn("decision=refuse", (self.tmp / "output").read_text())
        # The event names the commit before a push (it was marked ready just after the push,
        # and the run for the push was told "a draft"): the head as it is now is gated.
        rc, text, asked = self.job(one, **ready)
        self.assertEqual((rc, len(asked)), (1, 1), text)
        self.assertEqual(self.flag(asked[0], "--head"), two)
        self.assertIn("gating its head now", text)
        # A draft now, or closed: not gated, whatever the event said.
        for now in ({"NOW_STATE": "open", "NOW_DRAFT": "true"}, {"NOW_STATE": "closed", "NOW_DRAFT": "false"}):
            rc, text, asked = self.job(two, **now, SINCE=when)
            self.assertEqual((rc, asked), (0, []), text)
            self.assertIn("not gated", text)
            self.assertNotIn("decision=", (self.tmp / "output").read_text())
        # The ledger answers already: no decision of this job, so nothing is reported twice.
        rc, text, asked = self.job(two, **ready, FAKE_DECISION="answered")
        self.assertEqual((rc, len(asked)), (0, 1), text)
        self.assertIn("ledger entry 5 answers this already (refuse)", text)
        self.assertNotIn("decision=", (self.tmp / "output").read_text())
        # A job that does not read the pull request from the service (one that names a
        # commit itself) gates that commit and no other, and names no event.
        rc, text, asked = self.job(two)
        self.assertEqual((rc, len(asked), self.flag(asked[0], "--head"), self.flag(asked[0], "--since")),
                         (1, 1, two, None), text)
        rc, text, asked = self.job(one)
        self.assertEqual((rc, asked), (0, []), text)
        self.assertIn("has moved past", text)

    def test_holds(self):
        two = self.two
        ready = {"NOW_STATE": "open", "NOW_DRAFT": "false"}
        output = lambda: (self.tmp / "output").read_text()
        # The bot is always told how to read checks and labels; it asks only if the project holds merges.
        rc, text, asked = self.job(two, **ready, FAKE_DECISION="held")
        self.assertEqual((rc, len(asked)), (0, 1), text)                # held is no failure of the job
        self.assertIn("merge_facts.py", self.flag(asked[0], "--merge-facts"))
        self.assertNotIn("--resume", asked[0]); self.assertNotIn("--past-holds", asked[0])
        self.assertIn("decision=held", output()); self.assertNotIn("quiet=true", output())
        # Held again for the same reasons: decided, and not said twice.
        rc, text, asked = self.job(two, **ready, FAKE_DECISION="held", FAKE_REPEAT="1")
        self.assertIn("quiet=true", output())
        # A label set or taken off: gated only if held. Not held: nothing decided, nothing said.
        rc, text, asked = self.job(two, **ready, RESUME="1", FAKE_DECISION="idle")
        self.assertEqual(rc, 0, text)
        self.assertIn("--resume", asked[0])
        self.assertIn("merged or refused already", text); self.assertNotIn("decision=", output())
        # By hand: no commit and no author named; the head as it is, and who the service says.
        rc, text, asked = self.job("", **ready, AUTHOR="", NOW_AUTHOR="dave", PAST_HOLDS="1", FAKE_DECISION="accept")
        self.assertEqual(rc, 0, text)
        self.assertEqual((self.flag(asked[0], "--head"), self.flag(asked[0], "--author")), (two, "dave"))
        self.assertIn("--past-holds", asked[0])
        rc, text, asked = self.job("", AUTHOR="", NOW_AUTHOR="")
        self.assertEqual((rc, asked), (2, []), text)

    def test_a_check_finished(self):
        one, two = self.one, self.two
        pull = lambda n, head, **more: json.dumps({"number": n, "user": f"user{n}", "state": "open", "draft": False,
                                                   "head": head, **more})
        (self.tmp / "rave-pulls.jsonl").write_text("\n".join([
            pull(7, two), pull(8, two), pull(9, one), pull(10, two, draft=True), pull(11, two, state="closed"),
            pull(12, two)]) + "\n")                                    # 12: the list is stale, it has no such ref
        rc, text, asked = self.job(two, COMMAND="resume", FAKE_DECISION="held")
        self.assertEqual(rc, 0, text)
        self.assertEqual([(self.flag(a, "--pr"), self.flag(a, "--author"), self.flag(a, "--head")) for a in asked],
                         [("7", "user7", two), ("8", "user8", two)])
        self.assertTrue(all("--resume" in a and "--merge-facts" in a for a in asked))
        self.assertIn("accepted by the gate, and held: the check `screen` is still running",
                      (self.tmp / "summary").read_text())
        self.assertIn("decision=idle", (self.tmp / "output").read_text())    # main did not move
        (self.tmp / "summary").write_text("")
        rc, text, asked = self.job(two, COMMAND="resume", FAKE_DECISION="accept")
        self.assertIn("decision=accept", (self.tmp / "output").read_text())
        (self.tmp / "summary").write_text("")
        rc, text, asked = self.job(two, COMMAND="resume", FAKE_DECISION="idle")
        self.assertEqual((rc, len(asked)), (0, 2), text)
        self.assertEqual((self.tmp / "summary").read_text(), "")
        (self.tmp / "rave-pulls.jsonl").unlink()
        rc, text, asked = self.job(two, COMMAND="resume")
        self.assertEqual((rc, asked), (2, []), text)


if __name__ == "__main__":
    unittest.main()
