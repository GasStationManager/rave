#!/bin/bash
# Build the toy project from two different directories in a sandbox that
# binds the tree, the toolchain and a home at fixed paths, and compare what
# the build's own code saw and what the build wrote (DESIGN §6.8).
set -eu
here=$(cd "$(dirname "$0")" && pwd); toy="$here/../../tests/toy"
elan=${ELAN_HOME:-$HOME/.elan}
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
mkdir -p "$work/a/deep/er" "$work/b"
cp -r "$toy/." "$work/a/deep/er/"; cp -r "$toy/." "$work/b/"
for t in "$work/a/deep/er" "$work/b"; do cp "$here/Probe.lean" "$t/Spec/Probe.lean"; done
run() {
  bwrap --unshare-net --unshare-pid --unshare-uts --hostname rave --die-with-parent --clearenv \
    --setenv PATH /rave/elan/bin:/usr/bin:/bin --setenv HOME /rave/home --setenv ELAN_HOME /rave/elan \
    --setenv LANG C.UTF-8 --setenv TZ UTC \
    --dev /dev --proc /proc --tmpfs /tmp --ro-bind /usr /usr --ro-bind /bin /bin --ro-bind /lib /lib \
    --ro-bind /lib64 /lib64 --ro-bind /etc /etc \
    --ro-bind "$elan" /rave/elan --tmpfs /rave/home --bind "$1" /rave/tree --chdir /rave/tree "${@:2}"
}
run "$work/a/deep/er" lake build Spec.Probe Spec.Pos 2>&1 | grep -A5 'cwd=' > "$work/a.saw"
run "$work/b" lake build Spec.Probe Spec.Pos 2>&1 | grep -A5 'cwd=' > "$work/b.saw"
cat "$work/a.saw"
diff "$work/a.saw" "$work/b.saw" && echo "the two builds saw the same"
(cd "$work/a/deep/er/.lake/build" && find . -type f | sort | xargs sha256sum) > "$work/a.sum"
(cd "$work/b/.lake/build" && find . -type f | sort | xargs sha256sum) > "$work/b.sum"
diff "$work/a.sum" "$work/b.sum" && echo "the two builds wrote the same: $(wc -l < "$work/a.sum") files"
