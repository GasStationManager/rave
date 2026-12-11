"""The bot in jobs that share nothing but a remote repository: each job has
its own clone and its own state directory, as a CI runner does. Main moves by
a push that succeeds only on the main the gate checked, and the ledger lives
on a branch of the remote."""

import contextlib
import io
import json
import subprocess
import tempfile
import unittest
from pathlib import Path

from support import chain_ok, make_project, offer
from sources import pos
from rave.__main__ import main as rave
from rave.bot import Bot
from rave.remote import ABSENT, LedgerBranch, RemoteHub
from rave.shell import Hub, ShellError

LEDGER = "refs/heads/rave-ledger"


class Runner:
    """One job: a fresh clone of the shared repository and an empty state."""

    def __init__(self, dir: Path, origin: Hub):
        self.repo, self.state, self.origin = dir / "repo", dir / "state", origin
        subprocess.run(["git", "clone", "-q", str(origin.path), str(self.repo)], check=True)

    def fetch_pr(self, n: int) -> None:
        subprocess.run(["git", "-C", str(self.repo), "fetch", "-q", "origin",
                        f"+refs/pull/{n}/head:refs/rave/pr/{n}"], check=True)

    def gate(self, n: int, author: str, head: str) -> tuple[int, dict]:
        self.fetch_pr(n)
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            rc = rave(["submit", "--hub", str(self.repo), "--state", str(self.state), "--remote", "origin",
                       "--pr", str(n), "--author", author, "--head", head, "--json"])
        return rc, json.loads(out.getvalue())

    def bot(self) -> tuple[Bot, LedgerBranch]:
        bot = Bot(RemoteHub(self.repo), self.state)
        return bot, LedgerBranch(bot)


class Remote(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.tmp = Path(self._tmp.name)
        self.origin, _ = make_project(self.tmp)
        self.start = self.origin.rev("refs/heads/main")

    def runner(self, name: str) -> Runner:
        return Runner(self.tmp / name, self.origin)

    def pull_request(self, n: int, files: dict[str, str] | None = None) -> str:
        """A contributor's commit on the first main, as pull request `n`."""
        head = offer(self.origin, self.start, files or {f"Contrib/P{n}.lean": pos(n)})
        self.origin.git("update-ref", f"refs/pull/{n}/head", head)
        return head

    def ledger(self) -> list[dict]:
        text = self.origin.read(self.origin.rev(LEDGER), "ledger.jsonl")
        path = self.tmp / "ledger-read.jsonl"
        path.write_bytes(text)
        self.assertTrue(chain_ok(path))
        return [json.loads(l) for l in text.splitlines()]

    def parents(self, commit: str) -> list[str]:
        return self.origin.out("rev-list", "--parents", "-n", "1", commit).split()[1:]

    def test_two_jobs_one_repository(self):
        a, b = self.runner("a"), self.runner("b")
        one, two = self.pull_request(1), self.pull_request(2)
        three = self.pull_request(3, {"Spec/Extra.lean": "module\n"})

        rc, r = a.gate(1, "alice", one)
        self.assertEqual((rc, r["decision"]), (0, "accept"), r)
        first = self.origin.rev("refs/heads/main")
        self.assertEqual((first, self.parents(first)), (r["commit"], [self.start, one]))

        # The second job cloned before the first merge, and has kept nothing.
        rc, r = b.gate(2, "bob", two)
        self.assertEqual((rc, r["decision"]), (0, "accept"), r)
        second = self.origin.rev("refs/heads/main")
        self.assertEqual(self.parents(second), [first, two])
        files = self.origin.files(second)
        self.assertTrue({"Contrib/P1.lean", "Contrib/P2.lean"} <= set(files))
        self.assertNotIn("ledger.jsonl", files)

        rc, r = a.gate(3, "carol", three)
        self.assertEqual((rc, r["decision"], r["code"]), (1, "refuse", "path_not_allowed"), r)
        self.assertEqual(self.origin.rev("refs/heads/main"), second)

        entries = self.ledger()
        self.assertEqual(self.origin.files(self.origin.rev(LEDGER)), ["ledger.jsonl"])
        self.assertEqual([(e["pr"], e["author"]) for e in entries if e["event"] == "opened"],
                         [(1, "alice"), (2, "bob"), (3, "carol")])
        self.assertEqual([(e["pr"], e["commit"]) for e in entries if e["event"] == "merged"],
                         [(1, first), (2, second)])
        self.assertEqual([e["decision"]["decision"] for e in entries if e["event"] == "gate"],
                         ["accept", "accept", "refuse"])

    def test_main_and_the_ledger_move_under_a_job(self):
        a, b = self.runner("a"), self.runner("b")
        one, two = self.pull_request(1), self.pull_request(2)
        a.fetch_pr(1)
        bot, kept = a.bot()
        kept.pull()
        bot.open_pr("alice", 1)
        overtaken = []

        def another_job_merges(pr):
            if not overtaken:
                overtaken.append(b.gate(2, "bob", two))
        bot.before_merge = another_job_merges
        r = bot.submit(1, one)
        kept.push()

        self.assertEqual(overtaken[0][0], 0)
        self.assertEqual(r["decision"], "accept")
        tip = self.origin.rev("refs/heads/main")
        other = overtaken[0][1]["commit"]
        self.assertEqual((tip, self.parents(tip)), (r["commit"], [other, one]))
        entries = self.ledger()
        self.assertEqual(sorted((e["pr"], e["commit"]) for e in entries if e["event"] == "merged"),
                         sorted([(1, tip), (2, other)]))
        # The job that lost the race for main says so, and its entries come
        # after the other job's, which were pushed first.
        events = [(e["event"], e.get("pr")) for e in entries]
        self.assertIn(("raced", 1), events)
        self.assertLess(events.index(("merged", 2)), events.index(("opened", 1)))

    def test_a_job_stopped_between_its_pushes(self):
        a, b = self.runner("a"), self.runner("b")
        one, two = self.pull_request(1), self.pull_request(2)
        a.fetch_pr(1)
        bot, kept = a.bot()
        kept.start()
        bot.open_pr("alice", 1)
        first = bot.submit(1, one)["commit"]
        # ... and the job ends here, its ledger entries never pushed.

        # A job right after it leaves the fresh commit alone: its job may
        # still be writing.
        rc, r = b.gate(2, "bob", two)
        self.assertEqual(rc, 0)
        self.assertEqual([e["event"] for e in self.ledger()], ["opened", "gate", "merged"])

        bot, kept = b.bot()
        kept.pull()
        found = bot.recover(grace=0)
        self.assertEqual([(e["event"], e["commit"], e["pr"], e["base"], e["head"]) for e in found],
                         [("recovered", first, 1, self.start, one)])
        self.assertEqual(bot.recover(grace=0), [])
        kept.push()
        entries = self.ledger()
        self.assertEqual([e["event"] for e in entries], ["opened", "gate", "merged", "recovered"])
        self.assertEqual({e["commit"] for e in entries if "commit" in e},
                         set(self.origin.out("rev-list", "--first-parent", "main").split()) - {self.start})

    def test_what_a_refused_push_was_is_read_off_the_remote(self):
        a = self.runner("a")
        hub = RemoteHub(a.repo)
        tip = hub.rev("refs/heads/main")
        tree = hub.out("rev-parse", f"{tip}^{{tree}}")
        mine = hub.commit_tree(tree, [tip], "mine")
        theirs = self.origin.commit_tree(tree, [tip], "theirs")
        hook = self.origin.path / "hooks" / "update"

        # The remote refuses, and main there is as this job expected: an error.
        hook.write_text("#!/bin/sh\nexit 1\n")
        hook.chmod(0o755)
        with self.assertRaises(ShellError):
            hub.cas("refs/heads/main", mine, tip)
        self.assertEqual(self.origin.rev("refs/heads/main"), tip)

        # The remote refuses because main moved after it said where main
        # was: a lost race, whatever the refusal says.
        hook.write_text(f"#!/bin/sh\ngit update-ref \"$1\" {theirs}\nexit 1\n")
        self.assertFalse(hub.cas("refs/heads/main", mine, tip))
        self.assertEqual(self.origin.rev("refs/heads/main"), theirs)

    def test_a_push_that_fails_is_not_a_lost_race(self):
        a = self.runner("a")
        hub = RemoteHub(a.repo)
        tip = hub.rev("refs/heads/main")
        again = hub.commit_tree(hub.out("rev-parse", f"{tip}^{{tree}}"), [tip], "again")
        self.assertFalse(hub.cas("refs/heads/main", again, again))
        self.assertFalse(hub.cas("refs/heads/main", again, ABSENT))
        self.assertTrue(hub.cas("refs/heads/main", again, tip))
        self.assertEqual(self.origin.rev("refs/heads/main"), again)
        subprocess.run(["git", "-C", str(a.repo), "remote", "set-url", "origin", str(self.tmp / "gone")], check=True)
        for attempt in (lambda: hub.cas("refs/heads/main", tip, again), lambda: hub.rev("refs/heads/main"),
                        lambda: hub.fetch(LEDGER)):
            with self.assertRaises(ShellError):
                attempt()


if __name__ == "__main__":
    unittest.main()
