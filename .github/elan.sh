#!/bin/sh
# Install elan, Lean's version manager, and with it the toolchain the file
# `lean-toolchain` here names. elan is the released binary of the version
# below, and is run only if it is the file whose SHA-256 is written here:
# this runs in the job that can push to a project's main. To change the
# version, change it and the sums together (`sha256sum` of the release's
# files).
#
# What elan then fetches, the toolchain, is named by version and comes from
# Lean's own releases over TLS; elan has no digest to hold it to.
set -eu
version=v4.5.0
case "$(uname -s)-$(uname -m)" in
  Linux-x86_64)
    target=x86_64-unknown-linux-gnu
    sum=797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4 ;;
  Linux-aarch64)
    target=aarch64-unknown-linux-gnu
    sum=bcbd317af7c5b6a14c55cbaa601045f4bd2513ec36ae38cc0764bd894e270695 ;;
  *) echo "::error title=elan::no digest of elan is kept for $(uname -s) on $(uname -m)"; exit 1 ;;
esac
url="https://github.com/leanprover/elan/releases/download/$version/elan-$target.tar.gz"
toolchain="$(cat "$(dirname "$0")/../lean-toolchain")"

# A download can fail for a reason that is gone a moment later.
retry() {
  for wait in 5 15 45 0; do
    "$@" && return 0
    [ "$wait" = 0 ] || { echo "$1 failed; again in $wait s"; sleep "$wait"; }
  done
  return 1
}

if [ ! -x "$HOME/.elan/bin/elan" ]; then
  tmp="$(mktemp -d)"
  trap 'rm -rf "$tmp"' EXIT
  retry curl -sSfL --connect-timeout 20 --max-time 300 -o "$tmp/elan.tar.gz" "$url" \
    || { echo "::error title=elan::$url could not be fetched"; exit 1; }
  # A wrong file is not fetched again: it is not a matter of waiting.
  echo "$sum  $tmp/elan.tar.gz" | sha256sum -c --quiet - \
    || { echo "::error title=elan::$url is not the file whose digest is kept in .github/elan.sh"; exit 1; }
  tar -xzf "$tmp/elan.tar.gz" -C "$tmp" elan-init
  "$tmp/elan-init" -y --default-toolchain none
fi
if ! "$HOME/.elan/bin/elan" toolchain list | cut -d' ' -f1 | grep -qxF "$toolchain"; then
  retry "$HOME/.elan/bin/elan" toolchain install "$toolchain" \
    || { echo "::error title=elan::the toolchain $toolchain could not be installed"; exit 1; }
fi
