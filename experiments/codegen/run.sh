#!/usr/bin/env bash
# Runs the experiment and checks the outcomes README.md states.
set -u
cd "$(dirname "$0")" || exit 2
here=$PWD; work=$(mktemp -d); fail=0
say() { echo "$@"; }
check() { if [ "$2" = "$3" ]; then say "ok   $1"; else say "FAIL $1: expected '$3', got '$2'"; fail=1; fi; }
sysroot=$(cd project && lean --print-prefix)

( cd gen && python3 make.py && lake build ravegen ) >/dev/null 2>&1 || { say "FAIL: the generator did not build"; exit 1; }
gen=$here/gen/.lake/build/bin/ravegen

# 1. The test program: honest code, and a module with five forgeries.
cp -r project "$work/project"
( cd "$work/project" && lake build Main ) >/dev/null 2>&1   # code generation for Main fails in the ordinary build; the modules exist
mods=("Lib.Code:" "Lib.Evil:Lib.Code" "Main:Lib.Evil")
want='11|12|(true, false)|Except.ok { id := 1, bal := 4 }|Except.error "insufficient funds 7"|16|(12, 6)|true|e1 1|e2 42|e3 1|e4 42|e5 42|96|'
got=$(RAVEGEN=$gen python3 regen.py "$work/project" "$work/out" spike "$sysroot" "${mods[@]}" >/dev/null 2>&1 && "$work/out/main" | tr '\n' '|')
check "program regenerated from the .olean files alone" "$got" "$want"
python3 regen.py "$work/project" "$work/out2" spike "$sysroot" "${mods[@]}" >/dev/null 2>&1
check "the stock generator fails on this program" "$?" "1"

# 2. Nineteen common operations, one per module.
mkdir -p "$work/ops/G" "$work/ops/out"; cp project/lean-toolchain "$work/ops/"
printf 'name = "ops"\nleanOptions = { compiler.postponeCompile = true }\n[[lean_lib]]\nname = "G"\n' > "$work/ops/lakefile.toml"
n=0; while IFS= read -r body; do n=$((n+1)); printf 'module\npublic def t (xs ys : List Nat) (a : Array Nat) (s : String) : %s\n' "$body" > "$work/ops/G/T$n.lean"; done < ops.txt
stock=0; ours=0
for k in $(seq 1 $n); do
  ( cd "$work/ops" && lake build G.T$k ) >/dev/null 2>&1
  setup=$work/ops/.lake/build/ir/G/T$k.irsetup.json; lp=$work/ops/.lake/build/lib/lean:$sysroot/lib/lean
  LEAN_PATH=$lp "$sysroot/bin/leanir" "$setup" "$work/ops/out/s$k.ir" "$work/ops/out/s$k.c" >/dev/null 2>&1 && stock=$((stock+1))
  LEAN_PATH=$lp "$gen" "$setup" "$work/ops/out/o$k.ir" "$work/ops/out/o$k.c" >/dev/null 2>&1 && ours=$((ours+1))
done
check "operations the stock generator compiles, of $n" "$stock" "3"
check "operations the changed generator compiles, of $n" "$ours" "$n"
rm -rf "$work"; exit $fail
