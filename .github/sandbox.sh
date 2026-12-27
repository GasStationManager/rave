#!/bin/sh
# Make `bwrap` usable on this runner, doing as little as it takes, and say
# what it took. The gate confines every build of contributed code with it.
try() {
  bwrap --ro-bind / / --dev /dev --proc /proc --unshare-net --unshare-pid \
        --unshare-ipc --new-session --die-with-parent --chdir / true 2>/tmp/bwrap.err
}
say() { echo "::notice title=sandbox::$1"; }

if command -v bwrap >/dev/null && try; then say "bwrap works as the runner comes"; exit 0; fi
first="$(command -v bwrap >/dev/null && head -c 300 /tmp/bwrap.err || echo 'bwrap is not installed')"

if ! command -v bwrap >/dev/null; then
  sudo apt-get update -qq && sudo apt-get install -y -qq bubblewrap >/dev/null
  if try; then say "bwrap works after installing the bubblewrap package"; exit 0; fi
fi

# Ubuntu 24.04 lets only programs with an AppArmor profile make user
# namespaces. Give bwrap one, and nothing else.
if [ -d /etc/apparmor.d ]; then
  printf '%s\n' 'abi <abi/4.0>,' 'include <tunables/global>' \
    "profile bwrap $(command -v bwrap) flags=(unconfined) {" '  userns,' '}' \
    | sudo tee /etc/apparmor.d/bwrap >/dev/null
  sudo apparmor_parser -r /etc/apparmor.d/bwrap 2>/tmp/aa.err || true
  if try; then say "bwrap works after giving it an AppArmor profile (before: $first)"; exit 0; fi
fi

sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0 >/dev/null 2>&1 || true
if try; then say "bwrap works after lifting the user namespace restriction for all programs (before: $first)"; exit 0; fi

echo "::error title=sandbox::bwrap does not work here: $(head -c 300 /tmp/bwrap.err)"
exit 1
