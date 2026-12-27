"""What the jobs download: actions named by commit, and a released elan that
is run only if it is the file whose digest is kept."""

import hashlib
import io
import os
import re
import subprocess
import tarfile
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
FLOWS = [HERE / "action.yml", *sorted((HERE / ".github" / "workflows").glob("*.yml")),
         *sorted((HERE / "examples" / "github").glob("*.yml"))]

#: Stands in for the release's `elan-init`: it leaves an `elan` that notes
#: what it was asked, and fails the first time it is asked for a toolchain.
ELAN_INIT = """#!/bin/sh
echo "init $*" >> "$HOME/calls"
mkdir -p "$HOME/.elan/bin"
cat > "$HOME/.elan/bin/elan" <<'EOF'
#!/bin/sh
echo "elan $*" >> "$HOME/calls"
[ "$2" = list ] && cat "$HOME/toolchains" 2>/dev/null
[ "$2" = install ] && [ ! -e "$HOME/again" ] && { touch "$HOME/again"; exit 1; }
exit 0
EOF
chmod +x "$HOME/.elan/bin/elan"
"""

#: `curl` that fails `$FAILS` times and then gives `$SERVED`.
CURL = """#!/bin/sh
echo curl >> "$HOME/calls"
[ "$(grep -c curl "$HOME/calls")" -le "$FAILS" ] && exit 22
while [ "$1" != -o ]; do shift; done
cp "$SERVED" "$2"
"""


class Pins(unittest.TestCase):
    def test_actions_are_named_by_commit(self):
        seen: dict[str, set] = {}
        for flow in FLOWS:
            for line in flow.read_text().splitlines():
                m = re.match(r"\s*(?:- )?uses:\s*(\S+)(.*)", line)
                if not m or m[1] == "./" or m[1].startswith("GasStationManager/rave@"):
                    continue
                with self.subTest(f"{flow.name}: {line.strip()}"):
                    self.assertRegex(m[1], r"^[\w./-]+@[0-9a-f]{40}$")
                    self.assertRegex(m[2], r"^ # v\d+\.\d+\.\d+$")
                name, commit = m[1].split("@")
                seen.setdefault(name, set()).add((commit, m[2]))
        # One commit for each action, wherever it is used.
        self.assertEqual({name: len(at) for name, at in seen.items()},
                         {"actions/checkout": 1, "actions/cache": 1, "actions/upload-artifact": 1})

    def test_nothing_is_piped_to_a_shell(self):
        for file in (*FLOWS, HERE / ".github" / "elan.sh"):
            self.assertNotRegex(file.read_text(), r"curl[^\n]*\|\s*(ba)?sh\b", file.name)


class Elan(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        for d in ("bin", "home", "rave/.github"):
            (self.tmp / d).mkdir(parents=True)
        for name, text in {"curl": CURL, "sleep": '#!/bin/sh\necho "sleep $1" >> "$HOME/calls"\n',
                           "uname": '#!/bin/sh\n[ "$1" = -s ] && echo Linux || echo x86_64\n'}.items():
            (self.tmp / "bin" / name).write_text(text)
            (self.tmp / "bin" / name).chmod(0o755)
        self.served = self.tmp / "served.tar.gz"
        with tarfile.open(self.served, "w:gz") as tar:
            info = tarfile.TarInfo("elan-init")
            info.size, info.mode = len(ELAN_INIT), 0o755
            tar.addfile(info, io.BytesIO(ELAN_INIT.encode()))
        (self.tmp / "rave" / "lean-toolchain").write_text("leanprover/lean4:v9.9.9\n")
        self.script = (HERE / ".github" / "elan.sh").read_text()

    def install(self, digest: str | None = None, fails: int = 0) -> tuple[int, str, list[str]]:
        """Run the script, with `digest` in place of the one it keeps."""
        text = re.sub(r"sum=[0-9a-f]{64}", f"sum={digest}", self.script) if digest else self.script
        (self.tmp / "rave" / ".github" / "elan.sh").write_text(text)
        r = subprocess.run(["sh", str(self.tmp / "rave" / ".github" / "elan.sh")], capture_output=True, text=True,
                           env={"PATH": f"{self.tmp / 'bin'}:{os.environ['PATH']}", "HOME": str(self.tmp / "home"),
                                "SERVED": str(self.served), "FAILS": str(fails)})
        calls = self.tmp / "home" / "calls"
        said = calls.read_text().splitlines() if calls.exists() else []
        calls.unlink(missing_ok=True)
        return r.returncode, r.stdout + r.stderr, said

    def test_the_released_file_is_installed_and_failures_are_tried_again(self):
        good = hashlib.sha256(self.served.read_bytes()).hexdigest()
        rc, out, calls = self.install(good, fails=2)
        self.assertEqual(rc, 0, out)
        self.assertEqual(calls, ["curl", "sleep 5", "curl", "sleep 15", "curl",
                                 "init -y --default-toolchain none", "elan toolchain list",
                                 "elan toolchain install leanprover/lean4:v9.9.9", "sleep 5",
                                 "elan toolchain install leanprover/lean4:v9.9.9"])
        # What is there is not fetched again; another version's name is not taken for it.
        (self.tmp / "home" / "toolchains").write_text("leanprover/lean4:v9.9.9-rc1\n")
        self.assertEqual(self.install(good)[2], ["elan toolchain list", "elan toolchain install leanprover/lean4:v9.9.9"])
        (self.tmp / "home" / "toolchains").write_text("leanprover/lean4:v9.9.9 (default)\n")
        self.assertEqual(self.install(good)[2], ["elan toolchain list"])

    def test_another_file_is_not_run(self):
        rc, out, calls = self.install()
        self.assertEqual((rc, calls), (1, ["curl"]), out)
        self.assertIn("is not the file whose digest is kept", out)
        self.assertFalse((self.tmp / "home" / ".elan").exists())

    def test_a_download_that_keeps_failing_ends(self):
        rc, out, calls = self.install(fails=99)
        self.assertEqual((rc, calls.count("curl")), (1, 4), out)
        self.assertIn("could not be fetched", out)


if __name__ == "__main__":
    unittest.main()
