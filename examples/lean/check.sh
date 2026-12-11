#!/usr/bin/env bash
# Runs every example and checks the outcome each file's header states.
cd "$(dirname "$0")" || exit 2
fail=0
expect() {  # file  ok|error  pattern
  out=$(lean "$1" 2>&1); rc=$?
  if [ "$2" = ok ] && [ $rc -ne 0 ]; then echo "FAIL $1: expected to compile"; fail=1; return; fi
  if [ "$2" = error ] && [ $rc -eq 0 ]; then echo "FAIL $1: expected an error"; fail=1; return; fi
  if ! grep -qF -- "$3" <<<"$out"; then echo "FAIL $1: missing '$3'"; fail=1; return; fi
  echo "ok   $1"
}
expect HoleAsConstant.lean    ok    "'firstOrZero' depends on axioms: [sorryAx]"
expect LeakFillA.lean         ok    "'uses_order' does not depend on any axioms"
expect LeakFillB.lean         error "Not a definitional equality"
expect ParametricBarrier.lean error "Not a definitional equality"
expect ParametricLink.lean    ok    "'linkedA' does not depend on any axioms"
expect VcgenParametric.lean   ok    "'linked' depends on axioms: [propext, Classical.choice, Quot.sound]"
expect Specialize.lean        ok    "iter._at_.linked.spec_0"
expect UnsafeTwin.lean        ok    "42"
expect TamperCompiled.lean    ok    "42"
expect DerivedCopy.lean       ok    "(1021, 21, 1021, 21)"

link() {  # dir  ok|error  pattern
  out=$( cd "clash/$1" && lean -o P1.olean P1.lean && lean -o P2.olean P2.lean && LEAN_PATH=. lean Link.lean 2>&1 ); rc=$?
  rm -f clash/$1/*.olean
  if [ "$2" = ok ] && [ $rc -ne 0 ]; then echo "FAIL clash/$1: expected to link"; fail=1; return; fi
  if [ "$2" = error ] && [ $rc -eq 0 ]; then echo "FAIL clash/$1: expected an error"; fail=1; return; fi
  if ! grep -qF -- "$3" <<<"$out"; then echo "FAIL clash/$1: missing '$3'"; fail=1; return; fi
  echo "ok   clash/$1"
}
project() {  # dir  pattern: build the modules, then the program, and run it
  tmp=$(mktemp -d); cp -r "$1"/. "$tmp"
  out=$( cd "$tmp" && lake build +Lib.A +Lib.B >/dev/null 2>&1 && lake build main >/dev/null 2>&1 && .lake/build/bin/main 2>&1 ); rc=$?
  rm -rf "$tmp"
  if [ $rc -ne 0 ]; then echo "FAIL $1: expected to build and run"; fail=1; return; fi
  if ! grep -qxF -- "$2" <<<"$out"; then echo "FAIL $1: expected '$2', got '$out'"; fail=1; return; fi
  echo "ok   $1"
}
link bare       error "environment already contains 'helper' from P1"
link namespaced ok    "3"
project iotamper "42"
exit $fail
