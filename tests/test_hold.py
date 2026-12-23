"""A project may hold an accepted contribution: until a check of its own
succeeded for the commit, and while a label is set."""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from support import TOY, chain_ok, make_project, offer
from sources import pos
from rave.shell import ShellError, core

MERGE = '\n[merge]\nrequire_checks = ["screen"]\nhold_labels = ["review:hold"]\n'
RAN = lambda conclusion, name="screen": {"name": name, "status": "completed", "conclusion": conclusion}


class Hold(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        tmp = Path(self._tmp.name)
        src = tmp / "src"
        subprocess.run(["cp", "-r", str(TOY), str(src)], check=True)
        (src / "rave.toml").write_text((src / "rave.toml").read_text() + MERGE)
        self.hub, self.bot = make_project(tmp, source=src)
        self.facts = {"checks": [], "labels": []}
        self.asked = []
        def read(pr, head):
            self.asked.append((pr, head))
            return self.facts
        self.bot.merge_facts = read

    def tearDown(self):
        self._tmp.cleanup()

    def offer(self, author="carol"):
        n = self.bot.open_pr(author)
        return n, offer(self.hub, self.hub.rev("refs/heads/main"), {f"Contrib/P{n}.lean": pos(n)})

    def events(self, pr):
        return [e["event"] for e in self.bot.ledger() if e.get("pr") == pr and e["event"] != "open"]

    def test_held_until_the_check_succeeds(self):
        n, head = self.offer()
        main = self.hub.rev("refs/heads/main")
        r = self.bot.submit(n, head)
        self.assertEqual((r["decision"], r["reasons"], r["repeat"]),
                         ("held", [{"code": "check_missing", "check": "screen"}], False))
        self.assertEqual(self.hub.rev("refs/heads/main"), main)        # nothing moved
        self.assertEqual(self.asked, [(n, head)])                      # asked about the commit that was gated
        # A run that failed, then one still going: held, and for the newest run's reason.
        self.facts["checks"] = [RAN("failure")]
        r = self.bot.submit(n, head)
        self.assertEqual(r["reasons"], [{"code": "check_failed", "check": "screen", "conclusion": "failure"}])
        self.facts["checks"].append({"name": "screen", "status": "in_progress", "conclusion": None})
        r = self.bot.submit(n, head)
        self.assertEqual((r["reasons"], r["repeat"]), ([{"code": "check_running", "check": "screen"}], False))
        self.assertTrue(self.bot.submit(n, head)["repeat"])            # the same again: nothing new to say
        # It succeeds, and another check's failure is nobody's business here.
        self.facts["checks"] += [RAN("success"), RAN("failure", "lint")]
        r = self.bot.submit(n, head)
        self.assertEqual(r["decision"], "accept")
        self.assertEqual(self.hub.rev("refs/heads/main"), r["commit"])
        self.assertEqual(self.events(n)[-2:], ["gate", "merged"])
        self.assertNotIn("past_holds", self.bot.ledger()[-1])
        self.assertTrue(chain_ok(self.bot.ledger_path))

    def test_a_label_holds_and_a_maintainer_goes_past(self):
        n, head = self.offer()
        self.facts = {"checks": [RAN("success")], "labels": ["bug", "review:hold"]}
        r = self.bot.submit(n, head)
        self.assertEqual((r["decision"], r["reasons"]), ("held", [{"code": "label", "label": "review:hold"}]))
        self.asked.clear()
        r = self.bot.submit(n, head, past_holds=True)
        self.assertEqual(r["decision"], "accept")
        self.assertEqual(self.asked, [])
        self.assertTrue(self.bot.ledger()[-1]["past_holds"])

    def test_a_hold_is_no_answer_and_no_refusal(self):
        n, head = self.offer()
        r = self.bot.submit(n, head)
        self.assertEqual(r["decision"], "held")
        after = self.bot.ledger()[-1]["time"]
        # An event from before the hold was recorded: a gate's entry would answer it, a hold does not.
        self.facts["checks"] = [RAN("success")]
        r = self.bot.submit(n, head, since="2000-01-01T00:00:00Z")
        self.assertEqual(r["decision"], "accept", r)
        # Merged: now the ledger answers, and an event that could only lift a hold finds none.
        self.assertEqual(self.bot.submit(n, head, since=after)["decision"], "answered")
        self.assertEqual(self.bot.submit(n, head, resume=True)["decision"], "idle")

    def test_resume_leaves_what_is_decided(self):
        # A refusal is not held: a label put on it starts nothing, and says nothing twice.
        bad = self.bot.open_pr("mallory")
        wrong = offer(self.hub, self.hub.rev("refs/heads/main"),
                      {f"Contrib/P{bad}.lean": pos(bad, body="def term : Spec.Pos := ⟨0, sorry⟩")})
        self.assertEqual(self.bot.submit(bad, wrong)["decision"], "refuse")
        entries = len(self.bot.ledger())
        self.assertEqual(self.bot.submit(bad, wrong, resume=True)["decision"], "idle")
        self.assertEqual(len(self.bot.ledger()), entries)
        self.assertEqual(self.asked, [])                                # a refusal is never asked about
        # Never judged: the event that should have had it gated may have been lost, so it is gated.
        n, head = self.offer()
        self.assertEqual(self.bot.submit(n, head, resume=True)["decision"], "held")
        # Held: resumed, and merged once nothing holds it.
        self.facts["checks"] = [RAN("success")]
        self.assertEqual(self.bot.submit(n, head, resume=True)["decision"], "accept")

    def test_a_new_commit_is_asked_about_itself(self):
        n, head = self.offer()
        self.assertEqual(self.bot.submit(n, head)["decision"], "held")
        # The check passed for the first commit; the pull request then moved.
        second = offer(self.hub, self.hub.rev("refs/heads/main"),
                       {f"Contrib/P{n}.lean": pos(n, body="def term : Spec.Pos := ⟨2, by decide⟩")})
        by_commit = {head: [RAN("success")], second: []}
        self.bot.merge_facts = lambda pr, h: {"checks": by_commit[h], "labels": []}
        r = self.bot.submit(n, second)
        self.assertEqual((r["decision"], r["head"]), ("held", second))
        self.assertEqual(self.bot.submit(n, second, resume=True)["decision"], "held")

    def test_no_way_to_read_is_no_merge(self):
        n, head = self.offer()
        main = self.hub.rev("refs/heads/main")
        self.bot.merge_facts = None
        with self.assertRaises(ShellError):
            self.bot.submit(n, head)
        self.assertEqual(self.hub.rev("refs/heads/main"), main)
        self.assertEqual(self.bot.submit(n, head, dry_run=True)["decision"], "accept")   # a contributor's check

    def test_the_command_line(self):
        n, head = self.offer()
        facts = Path(self._tmp.name) / "facts.json"
        facts.write_text(json.dumps({"checks": [], "labels": []}))
        seen = Path(self._tmp.name) / "seen"
        cmd = [sys.executable, "-m", "rave", "submit", "--hub", str(self.hub.path), "--state", str(self.bot.state),
               "--pr", str(n), "--head", head,
               "--merge-facts", f'echo "$RAVE_PR $RAVE_HEAD" >> {seen}; cat {facts}']
        run = lambda *more: subprocess.run(cmd + list(more), capture_output=True, text=True, cwd=Path(__file__).parent.parent)
        r = run()
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("accepted, and held: the check `screen` has not run for this commit", r.stdout)
        self.assertEqual(seen.read_text(), f"{n} {head}\n")
        facts.write_text("not json")
        r = run()
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("did not print what was asked", r.stderr + r.stdout)
        facts.write_text(json.dumps({"checks": [RAN("success")], "labels": []}))
        r = run("--resume", "--json")
        self.assertEqual(json.loads(r.stdout)["decision"], "accept", r.stderr)


FAKE_GH = """#!/usr/bin/env python3
import json, sys
path = sys.argv[sys.argv.index("api") + 2] if sys.argv[2] == "--paginate" else sys.argv[2]
if "/check-runs" in path:
    assert path.startswith("repos/o/r/commits/abc123/"), path
    # As --jq prints them: one object a line, already filtered to GitHub Actions' own.
    for r in ({"id": 30, "name": "screen", "status": "completed", "conclusion": "success"},
              {"id": 10, "name": "screen", "status": "completed", "conclusion": "failure"},
              {"id": 20, "name": "lint", "status": "in_progress", "conclusion": None}):
        print(json.dumps(r))
elif path.startswith("repos/o/r/issues/7/labels"):
    print(json.dumps("review:hold")); print(json.dumps("bug"))
else:
    sys.exit("unexpected: " + path)
"""


class Reading(unittest.TestCase):
    """What the action's reader hands the bot, with a stand-in for `gh`."""

    def test_checks_oldest_first_and_labels(self):
        with tempfile.TemporaryDirectory() as tmp:
            gh = Path(tmp) / "gh"
            gh.write_text(FAKE_GH); gh.chmod(0o755)
            script = Path(__file__).parent.parent / ".github" / "merge_facts.py"
            env = {"PATH": f"{tmp}:/usr/bin:/bin", "GITHUB_REPOSITORY": "o/r", "RAVE_PR": "7", "RAVE_HEAD": "abc123"}
            r = subprocess.run([sys.executable, str(script)], capture_output=True, text=True, env=env)
            self.assertEqual(r.returncode, 0, r.stderr)
            facts = json.loads(r.stdout)
            self.assertEqual([(c["name"], c["conclusion"]) for c in facts["checks"]],
                             [("screen", "failure"), ("lint", None), ("screen", "success")])
            self.assertEqual(facts["labels"], ["review:hold", "bug"])
            # The core takes it as it is: the newest run of the required check decides.
            hold = core({"op": "hold", "merge": {"require_checks": ["screen"], "hold_labels": ["review:hold"]}, **facts})
            self.assertEqual(hold["reasons"], [{"code": "label", "label": "review:hold"}])
            # The service does not answer: no facts, and the bot merges nothing (see Hold).
            gh.write_text("#!/bin/sh\necho 'HTTP 403' >&2; exit 1\n")
            r = subprocess.run([sys.executable, str(script)], capture_output=True, text=True, env=env)
            self.assertNotEqual(r.returncode, 0)
            self.assertEqual(r.stdout, "")


class Decision(unittest.TestCase):
    def test_no_rule_holds_nothing(self):
        r = core({"op": "hold", "checks": [RAN("failure")], "labels": ["review:hold"]})
        self.assertEqual((r["merge"], r["asks"], r["reasons"]), (True, False, []))

    def test_reasons_in_the_rules_order(self):
        rule = {"require_checks": ["b", "a"], "hold_labels": ["y", "x"]}
        r = core({"op": "hold", "merge": rule, "checks": [RAN("success", "a"), RAN("cancelled", "b")],
                  "labels": ["x", "y", "z"]})
        self.assertFalse(r["merge"])
        self.assertEqual(r["reasons"], [{"code": "check_failed", "check": "b", "conclusion": "cancelled"},
                                        {"code": "label", "label": "y"}, {"code": "label", "label": "x"}])


if __name__ == "__main__":
    unittest.main()
