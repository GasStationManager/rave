"""What a build that runs contributed code can leave behind, and what the bot
does with it afterwards: it follows no link out of a tree it built in, keeps
nothing of a build but its plain compiled files, and takes the probe's word
only when the probe gave it in full."""

import json
import os
import shutil
import stat
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from support import ProjectCase, offer
from sources import FOLD, GOOD_TERM, MAX, fill_in, pos
from rave import shell
from rave.bot import Bot


def at_build(*commands: list[str]) -> str:
    """Lean that runs `commands` while its file is compiled."""
    runs = "\n".join(
        f'#eval (do let _ ← IO.Process.run {{cmd := "{c[0]}", args := #['
        + ", ".join(f'"{a}"' for a in c[1:]) + "]} : IO Unit)" for c in commands)
    return runs + "\n" + GOOD_TERM


def links_under(dir: Path) -> list[str]:
    return sorted(str(Path(at, n).relative_to(dir)) for at, ds, fs in os.walk(dir)
                  for n in ds + fs if Path(at, n).is_symlink())


class Links(ProjectCase):
    """A file outside the workspace, and builds that plant links to it."""

    @classmethod
    def prepare(cls):
        cls.outside = Path(cls._tmp.name) / "outside"
        cls.outside.mkdir()
        cls.victim = cls.outside / "victim.txt"
        cls.victim.write_text("as it was")
        cls.bot.built(cls.main())

    def unchanged(self):
        self.assertEqual(self.victim.read_text(), "as it was")
        self.assertEqual(sorted(p.name for p in self.outside.iterdir()), ["victim.txt"])

    def test_links_outside_the_build_directory_are_not_written_through(self):
        hub, bot = self.hub, self.bot
        n = bot.open_pr("mallory")
        # Every name the bot has ever written in a workspace after a build,
        # and the build directory's neighbours, as links to the file outside.
        body = at_build(["ln", "-sfn", str(self.victim), ".rave-compiled.json"],
                        ["ln", "-sfn", str(self.victim), "rave-manifest.json"],
                        ["ln", "-sfn", str(self.outside), ".lake/config"],
                        ["ln", "-sfn", str(self.victim), "Spec/Planted.lean"])
        r = bot.submit(n, offer(hub, self.main(), {f"Contrib/P{n}.lean": pos(n, body=body)}))
        # Nothing it compiled is wrong, so it is merged; and what is kept of
        # the build is its compiled files, held apart from their digests.
        self.assertEqual(r["decision"], "accept", r)
        self.unchanged()
        main = self.main()
        kept = bot.cache / main
        self.assertEqual(sorted(p.name for p in kept.iterdir()), ["ir", "lib"])
        self.assertEqual(links_under(kept), [])
        self.assertTrue(all(stat.S_ISREG(f.lstat().st_mode) for f in kept.rglob("*") if not f.is_dir()))
        self.assertFalse([f for f in kept.rglob("*.lean")])
        self.assertTrue((bot.manifests / f"{main}.json").is_file())
        self.assertTrue(bot._intact(main))
        # The next pull request builds on that, from git's sources: the link
        # planted under `Spec/` is not among them.
        m = bot.open_pr("alice")
        r = bot.submit(m, offer(hub, main, {f"Contrib/P{m}.lean": pos(m)}))
        self.assertEqual(r["decision"], "accept", r)
        self.assertNotIn("Spec/Planted.lean", hub.files(self.main()))
        self.unchanged()

    def test_links_inside_the_build_directory_refuse_the_build(self):
        hub, bot = self.hub, self.bot
        start = self.main()
        cases = {
            # A compiled file of main replaced by a link to a file with no end.
            "lib/lean/Spec/Pos.olean": ["ln", "-sfn", "/dev/zero", ".lake/build/lib/lean/Spec/Pos.olean"],
            # A new directory that is a link out of the tree.
            "lib/lean/Extra": ["ln", "-sfn", str(self.outside), ".lake/build/lib/lean/Extra"],
            # A new file that is a link out of the tree.
            "lib/lean/Extra.olean": ["ln", "-sfn", str(self.victim), ".lake/build/lib/lean/Extra.olean"],
            # Something to read that is not a file.
            "lib/lean/Pipe.olean": ["mkfifo", ".lake/build/lib/lean/Pipe.olean"],
        }
        for path, command in cases.items():
            with self.subTest(path):
                n = bot.open_pr("mallory")
                r = bot.submit(n, offer(hub, start, {f"Contrib/P{n}.lean": pos(n, body=at_build(command))}))
                self.assertEqual((r["decision"], r["code"], r["detail"]), ("refuse", "build_tampered", path))
                self.unchanged()
        self.assertEqual(self.main(), start)
        self.assertTrue(bot._intact(start))

    def test_the_build_directory_itself_as_a_link(self):
        with tempfile.TemporaryDirectory() as tmp:
            tree = Path(tmp) / "tree"
            (tree / ".lake").mkdir(parents=True)
            (tree / ".lake" / "build").symlink_to(self.bot.cache / self.main())
            self.assertEqual(shell.tree_artifacts(tree), {})
            copy = Path(tmp) / "copy"
            (tree / ".lake" / "build").unlink()
            (tree / ".lake" / "build" / "lib").mkdir(parents=True)
            (tree / ".lake" / "build" / "lib" / "a.olean").write_bytes(b"a")
            (tree / ".lake" / "build" / "lib" / "b.olean").symlink_to(self.victim)
            found = shell.tree_artifacts(tree, copy_to=copy)
            self.assertEqual(found["lib/b.olean"], shell.NOT_A_FILE)
            self.assertEqual(sorted(str(p.relative_to(copy)) for p in copy.rglob("*")), ["lib", "lib/a.olean"])

    def test_a_kept_build_that_was_changed_is_not_used(self):
        hub, bot = self.hub, self.bot
        main = self.main()
        kept = bot.built(main)
        olean = kept / "lib" / "lean" / "Spec" / "Pos.olean"
        good = olean.read_bytes()
        try:
            olean.write_bytes(b"not what the bot built")
            self.assertFalse(bot._intact(main))
            self.assertEqual((bot.built(main) / "lib" / "lean" / "Spec" / "Pos.olean").read_bytes(), good)
        finally:
            self.assertTrue(bot._intact(main))


@unittest.skipUnless(shutil.which("bwrap"), "needs bwrap")
class Reads(ProjectCase):
    """What a build of contributed code can see of the machine it runs on."""

    def gate(self, command: str) -> str:
        n = self.bot.open_pr("mallory")
        body = at_build(["sh", "-c", command])
        r = self.bot.submit(n, offer(self.hub, self.main(), {f"Contrib/P{n}.lean": pos(n, body=body)}),
                            dry_run=True)
        return r["decision"] if r["decision"] == "accept" else r["code"]

    def test_a_build_sees_its_tree_and_the_toolchain_and_little_else(self):
        secret = Path(self._tmp.name) / "secret.txt"
        secret.write_text("a credential")
        with mock.patch.dict(os.environ, {"RAVE_TEST_TOKEN": "a credential"}):
            # The commands do run, and a failing one fails the build.
            self.assertEqual(self.gate("test -e lakefile.toml"), "accept")
            self.assertEqual(self.gate("false"), "build_failed")
            for name, command in {
                "a file elsewhere on the machine": f"test ! -e {secret}",
                "the bot's ledger": f"test ! -e {self.bot.ledger_path}",
                "the repository": f"test ! -e {self.hub.path}",
                "the bot's kept builds": f"test ! -e {self.bot.cache}",
                "the bot's environment": "test -z $RAVE_TEST_TOKEN",
                "the gate's source": f"test ! -e {shell.HERE / 'rave'}",
            }.items():
                with self.subTest(name):
                    self.assertEqual(self.gate(command), "accept")

    def test_a_build_sees_the_same_machine_everywhere(self):
        # Its tree, Lean and its home are at fixed paths, and nothing is at
        # the paths they really have: a file cannot come to depend on where
        # it was built by accident.
        tools = shell.tool_env()
        elan = Path(tools.get("ELAN_HOME") or Path.home() / ".elan")
        if Path(shutil.which("lake", path=tools["PATH"])).parent != elan / "bin":
            self.skipTest("Lean is not installed by elan here")
        for name, command in {
            "where its tree is": f"test $(pwd -P) = {shell.TREE_AT}",
            "the directories above its tree": f"test ! -e {self.bot.work}",
            "the bot's directory": f"test ! -e {self.bot.state}",
            "where Lean really is": f"test ! -e {elan} || test {elan} = {shell.ELAN_AT}",
            # (No double quotes: the command is put into a Lean string.)
            "the home directory": f"test $HOME = {shell.HOME_AT} && test -z $(ls -A $HOME)",
            "the search path": f"case $PATH in *{shell.ELAN_AT}/bin:{shell.FIXED_PATH}) true;; *) false;; esac",
            "the machine's name": "test $(cat /proc/sys/kernel/hostname) = rave",
            "the time zone": "test $TZ = UTC",
        }.items():
            with self.subTest(name):
                self.assertEqual(self.gate(command), "accept")
        self.assertEqual(self.gate(f"test -e {self.bot.work.parent.parent}"), "build_failed")

    def test_a_tree_is_not_asked_where_its_dependencies_are(self):
        # A build can point its own link to the dependencies anywhere. What
        # runs on the tree afterwards is given the place the bot knows.
        tmp = Path(self._tmp.name)
        tree, deps, elsewhere = tmp / "tree", tmp / "deps", tmp / "elsewhere"
        for d in (tree / ".lake", deps / "lib" / ".lake" / "build" / "lib" / "lean",
                  elsewhere / "lib" / ".lake" / "build" / "lib" / "lean"):
            d.mkdir(parents=True)
        (tree / ".lake" / "packages").symlink_to(elsewhere)
        for given in (deps, None):
            reads = [*shell.tree_reads(tree, given), *map(Path, shell.lean_path(tree, given).split(os.pathsep))]
            args = shell.confined(["true"], tree, [], shell.tree_reads(tree, given))
            for path in (*reads, *map(Path, (a for a in args if a.startswith("/")))):
                self.assertFalse(path.is_relative_to(elsewhere), path)
        # A tree the caller made itself is taken as it is.
        self.assertIn(elsewhere, shell.tree_reads(tree))


class ColdAndWarm(ProjectCase):
    def test_a_build_on_kept_files_and_a_build_from_nothing_agree(self):
        hub, bot = self.hub, self.bot
        lib = self.merge("carol", lambda n: {f"Lib/P{n}/Fold.lean": fill_in(FOLD, n)})
        self.merge("carol", lambda n: {f"Contrib/P{n}.lean": fill_in(MAX, n, L=lib)})
        main = self.main()
        cold = Bot(hub.path, Path(self._tmp.name) / "cold")
        cold.built(main)

        def compiled(b: Bot) -> dict:
            # All that Lean wrote. Left out is the build tool's own notes,
            # which name the directory the build ran in.
            listing = json.loads((b.manifests / f"{main}.json").read_text())
            return {f: h for f, h in listing.items() if not f.endswith((".trace", ".setup.json"))}

        self.assertEqual(compiled(bot), compiled(cold))
        self.assertGreater(len(compiled(bot)), 50)
        # And they come to one decision on the next pull request.
        n = bot.open_pr("dave")
        head = offer(hub, main, {f"Contrib/P{n}.lean": pos(n)})
        cold.record("opened", pr=n, author="dave")
        a, b = bot.submit(n, head, dry_run=True), cold.submit(n, head, dry_run=True)
        for r in (a, b):
            r["build"].pop("seconds")
        self.assertEqual(a, b)
        self.assertEqual(a["decision"], "accept")


#: Stand-ins for the probe: each answers for the modules it is asked about in
#: a way that is not an observation.
BAD_PROBES = {
    "answers twice": 'for m in "$@"; do echo "{\\"module\\": \\"$m\\", \\"found\\": true}"; '
                     'echo "{\\"module\\": \\"$m\\", \\"found\\": true}"; done',
    "answers for another module": 'for m in "$@"; do echo "{\\"module\\": \\"Spec.Pos\\", \\"found\\": true}"; done',
    "leaves one out": 'echo "{\\"module\\": \\"$1\\", \\"found\\": true}"',
    "answers and fails": 'for m in "$@"; do echo "{\\"module\\": \\"$m\\", \\"found\\": true}"; done; exit 3',
    "answers on the wrong stream": 'for m in "$@"; do echo "{\\"module\\": \\"$m\\", \\"found\\": true}" >&2; done',
    "says something else too": 'echo "warning"; for m in "$@"; do echo "{\\"module\\": \\"$m\\", \\"found\\": true}"; done',
    "does not end": 'sleep 600',
}


class Probe(unittest.TestCase):
    def ask(self, script: str, modules: list[str], timeout: float = 30) -> list[dict]:
        with tempfile.TemporaryDirectory() as tmp:
            for tool in ("rave-core", "rave-gen", "rave-export"):
                (Path(tmp) / tool).symlink_to(shell.bin_dir() / tool)
            fake = Path(tmp) / "rave-probe"
            fake.write_text("#!/bin/sh\nshift 2\n" + script + "\n")
            fake.chmod(0o755)
            with mock.patch.dict(os.environ, {"RAVE_BIN": tmp}):
                return shell.probe("", modules, {}, timeout)

    def test_an_answer_that_is_not_one_is_no_observation(self):
        good = 'for m in "$@"; do echo "{\\"module\\": \\"$m\\", \\"found\\": true}"; done; echo "note" >&2'
        self.assertEqual([p["module"] for p in self.ask(good, ["A", "B"])], ["A", "B"])
        for name, script in BAD_PROBES.items():
            with self.subTest(name), self.assertRaises(shell.ShellError):
                self.ask(script, ["A", "B"], timeout=3)

    def test_many_modules_are_read_a_few_to_a_run(self):
        # One run of the probe keeps every module it read: a plan of 93
        # interfaces took 13.9 GB. Each run answers for at most PROBE_BATCH
        # modules, and the answers come back for all of them, in order.
        mods = [f"M{i}" for i in range(2 * shell.PROBE_BATCH + 3)]
        counting = 'for m in "$@"; do echo "{\\"module\\": \\"$m\\", \\"found\\": true, \\"run\\": $#}"; done'
        got = self.ask(counting, mods)
        self.assertEqual([p["module"] for p in got], mods)
        self.assertEqual(max(p["run"] for p in got), shell.PROBE_BATCH)
        self.assertEqual(got[-1]["run"], 3)
        # A run that goes wrong is a failure of the whole question.
        late = 'for m in "$@"; do [ "$m" = M9 ] && exit 3; echo "{\\"module\\": \\"$m\\", \\"found\\": true}"; done'
        with self.assertRaises(shell.ShellError):
            self.ask(late, mods)

    def test_an_export_that_leaves_more_than_its_files_is_refused(self):
        # The exporter reads files a build wrote. If that got the better of
        # it, it must not be able to aim a later write of the bot's.
        outputs = 'echo x > "$3"; echo x > "$4"; echo "{}" > "$5"; cd "$(dirname "$3")"; '
        cases = {"": True,
                 "ln -s /etc/hostname program": False,
                 "ln -s /etc/hostname report.json": False,
                 "rm main.export; ln -s /etc/hostname main.export": False,
                 "mkdir more": False,
                 "exit 1": False}
        for extra, expected in cases.items():
            with self.subTest(extra), tempfile.TemporaryDirectory() as tmp:
                bins, tree, out = (Path(tmp) / n for n in ("bin", "tree", "out"))
                bins.mkdir()
                tree.mkdir()
                fake = bins / "rave-export"
                fake.write_text("#!/bin/sh\n" + outputs + extra + "\n")
                fake.chmod(0o755)
                with mock.patch.dict(os.environ, {"RAVE_BIN": str(bins)}):
                    ok, log = shell.export_root(tree, "Link.R1", "Link.R1.term", out, 30)
                self.assertEqual(ok, expected, log)

    def test_the_probe_reads_a_tree_without_running_anything_of_it(self):
        # A tree whose build file would leave a mark if the build tool read it.
        with tempfile.TemporaryDirectory() as tmp:
            tree = Path(tmp)
            mark = tree / "mark"
            (tree / "lakefile.lean").write_text(
                f'import Lake\nopen Lake DSL\n#eval IO.FS.writeFile "{mark}" "ran"\npackage evil\n')
            (tree / "lean-toolchain").write_text(shell.toolchain() + "\n")
            (tree / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
            probes = shell.probe(shell.lean_path(tree), ["Contrib.P1"], {})
            self.assertEqual([(p["module"], p["found"]) for p in probes], [("Contrib.P1", False)])
            self.assertFalse(mark.exists())


if __name__ == "__main__":
    unittest.main()
