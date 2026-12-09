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
exit $fail
