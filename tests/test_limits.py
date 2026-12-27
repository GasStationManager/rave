"""What a confined command may use of the machine, and that it ends when it
is told to."""

import os
import resource
import shutil
import subprocess
import tempfile
import time
import unittest
import uuid
from pathlib import Path
from unittest import mock

import support  # noqa: F401  (makes `rave` importable)
from rave import shell

GB = shell.GB
MINE = {"RAVE_MAX_MEMORY_GB", "RAVE_MAX_FILE_GB", "RAVE_MAX_PROCESSES"}


class Configured(unittest.TestCase):
    def limits(self, there=resource.RLIM_INFINITY, **env) -> dict:
        kept = {k: v for k, v in os.environ.items() if k not in MINE}
        with mock.patch.dict(os.environ, {**kept, **env}, clear=True), \
                mock.patch.object(shell.resource, "getrlimit", lambda _: (there, there)):
            return shell.limits()

    def test_what_is_set(self):
        most = self.limits()
        self.assertEqual((set(most), most["fsize"]), ({"fsize", "nproc"}, 4 * GB))
        self.assertGreaterEqual(most["nproc"], 4096)
        self.assertEqual(self.limits(RAVE_MAX_FILE_GB="none", RAVE_MAX_PROCESSES="50"), {"nproc": 50})
        # The system's own limit is not raised.
        self.assertEqual(self.limits(there=2 * GB)["fsize"], 2 * GB)
        for bad in ("8GB", "-1", "0", "1.5"):
            with self.assertRaisesRegex(shell.ShellError, "RAVE_MAX_FILE_GB"):
                self.limits(RAVE_MAX_FILE_GB=bad)
        with mock.patch.dict(os.environ, {"RAVE_MAX_MEMORY_GB": "3"}):
            self.assertEqual(shell.max_memory(), 3 * GB)
            os.environ["RAVE_MAX_MEMORY_GB"] = "none"
            self.assertIsNone(shell.max_memory())
            del os.environ["RAVE_MAX_MEMORY_GB"]
            machine = os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES")
            self.assertTrue(machine / 2 - GB < shell.max_memory() < machine or shell.max_memory() == GB)

    def test_nothing_runs_unlimited_for_want_of_a_program(self):
        with mock.patch.object(shell.shutil, "which", lambda *_, **__: None):
            with self.assertRaisesRegex(shell.ShellError, "prlimit"):
                shell.limited(["true"])


@unittest.skipUnless(shutil.which("bwrap"), "needs bwrap")
class Confined(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def python(self, text: str, timeout: float = 60, **env) -> tuple[int, str]:
        with mock.patch.dict(os.environ, env):
            return shell.run_confined(["/usr/bin/python3", "-c", text], self.dir, timeout, writable=[self.dir])

    def test_limits_hold_inside(self):
        rc, out = self.python("import resource as r\nprint(*[r.getrlimit(k)[1] for k in "
                              "(r.RLIMIT_FSIZE, r.RLIMIT_NPROC)])", RAVE_MAX_FILE_GB="1", RAVE_MAX_PROCESSES="77")
        self.assertEqual((rc, out.split()), (0, [str(GB), "77"]))
        rc, out = self.python("f = open('big', 'wb'); f.truncate(2 << 30)", RAVE_MAX_FILE_GB="1")
        self.assertNotEqual(rc, 0, out)
        self.assertEqual((self.dir / "big").stat().st_size, 0)

    def test_memory_is_counted_over_all_it_started(self):
        # Four processes with 0.4 GB each: none is over 1 GB, and together they are.
        text = ("import os, time\nos.fork(); os.fork()\n"
                "x = b'x' * (400 << 20)\nprint('here', flush=True)\ntime.sleep(60)")
        t0 = time.monotonic()
        rc, out = self.python(text, RAVE_MAX_MEMORY_GB="1")
        self.assertEqual(rc, shell.TOO_LARGE, out)
        self.assertIn("more than 1 GB of memory", out)
        self.assertLess(time.monotonic() - t0, 30)
        # What is asked for and not used, and what is only mapped, is not counted.
        rc, out = self.python("import mmap, time\nm = mmap.mmap(-1, 4 << 30, mmap.MAP_PRIVATE)\ntime.sleep(2)\nprint('done')",
                              RAVE_MAX_MEMORY_GB="1")
        self.assertEqual((rc, out.strip()), (0, "done"))

    @unittest.skipIf(os.getuid() == 0, "the system does not hold root to a number of processes")
    def test_a_number_of_processes_is_the_most(self):
        rc, out = self.python("import os, time\nn = 0\ntry:\n  while n < 200:\n    if os.fork() == 0: time.sleep(60)\n"
                              "    n += 1\nexcept OSError: pass\nprint(n)", RAVE_MAX_PROCESSES="50")
        self.assertTrue(10 < int(out) <= 50, out)

    def test_a_build_of_contributed_code_is_limited(self):
        with mock.patch.dict(os.environ, {"RAVE_MAX_PROCESSES": "77"}):
            cmd = shell.confined_build(["/usr/bin/python3", "-c", "import resource as r; print(r.getrlimit(r.RLIMIT_NPROC)[1])"],
                                       self.dir, None)
        self.assertEqual(subprocess.run(cmd, capture_output=True, text=True).stdout.split(), ["77"])
        with mock.patch.object(shell, "run_bounded", return_value=(0, "")) as run:
            shell.build(self.dir, ["Spec.X"], confine=True, deps=None)
        self.assertEqual(run.call_args.kwargs["memory"], shell.max_memory())

    def test_it_has_no_terminal_and_none_of_the_machines_shared_memory(self):
        rc, out = self.python("import os; print(os.readlink('/proc/self/ns/ipc'))")
        self.assertEqual(rc, 0, out)
        self.assertNotEqual(out.strip(), os.readlink("/proc/self/ns/ipc"))
        rc, out = self.python("open('/dev/tty')")
        self.assertNotEqual(rc, 0, out)

    def test_it_is_stopped_at_its_time_with_all_it_started(self):
        # In a session of its own it is not in the process group that is
        # stopped: `bwrap` is, and takes it along.
        mark = uuid.uuid4().hex
        text = (f"import subprocess, sys, time\nsubprocess.Popen([sys.executable, '-c', 'import time; time.sleep(300) # {mark}'],"
                " start_new_session=True)\nopen('started', 'w').close()\ntime.sleep(300)")
        rc, _ = self.python(text, timeout=3)
        self.assertEqual(rc, shell.TIMED_OUT)
        self.assertTrue((self.dir / "started").exists())
        until = time.monotonic() + 5
        while (left := subprocess.run(["pgrep", "-f", mark], capture_output=True, text=True).stdout) \
                and time.monotonic() < until:
            time.sleep(0.1)
        self.assertEqual(left, "")


if __name__ == "__main__":
    unittest.main()
