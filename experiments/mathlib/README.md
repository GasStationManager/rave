# Experiment: programs for a project that depends on Mathlib

Question: does the route of DESIGN.md §6.6 (export the checked terms, judge
the text, generate the program from it where no contributed code runs) work
when the specification and the contributions import Mathlib?

    python3 experiments/mathlib/run.py WORKDIR

Needs Lean 4.36.0, a built rave (`lake build` at the top), about 10 GB in
WORKDIR and a network connection the first time (Mathlib v4.36.0 and its
prebuilt cache, about 7.4 GB). The judge also needs `bwrap`.

## The project

`project/` has the layout of DESIGN.md §4.4, written by hand.

| link | root | the contributed code |
|---|---|---|
| R1 | `Spec.Factor`: a function whose results are primes that multiply to the input | calls Mathlib's `Nat.primeFactorsList`; the two proofs are Mathlib lemmas |
| R2 | `Spec.SumSq`: a closed form for `∑ i ∈ Finset.range (n + 1), i ^ 2` | `n * (n + 1) * (2 * n + 1) / 6`, proved by induction with `simp` and `ring`; imports `Mathlib.Tactic` |
| R4 | `Spec.Report`: lines of text | imports all of `Mathlib`; 18 lines computed with `Finset`, `Multiset`, `ℚ`, `ZMod`, `Matrix`, primes, digits, gcd and others, and with its own structure, fold and recursive function over those types |
| R6 | `Spec.Report` | imports `Mathlib`, and with that alone replaces the code the compiler stored for its own function `f` (kernel: `f 0 = 1`) by code that returns 42 |

## Results

On 4 cores, 15 GB of memory. "First" is the first program built in a tree:
it compiles the C that Mathlib's cache ships for every module in scope.
"Again" is a later program with the same modules in scope.

| link | export | judge (`--paranoid`) | modules linked | program | first | again |
|---|---|---|---|---|---|---|
| R1 | 11.5 MB | 24 s | 2,361 | 139 MB | 90 s | 5 s |
| R2 | 14.4 MB | 23 s | 4,903 | 154 MB | 134 s | |
| R4 | 35.9 MB | 34 s | 11,127 | 171 MB | 181 s | 15 s |
| R6 | 1.2 MB | 14 s | 11,127 | 171 MB | | 15 s |

- Every judge run accepts: Lean's kernel and the four other checkers
  re-check the Mathlib theorems the terms use (3,000 to 8,100 declarations).
- R1 and R2 print the right values.
- R4 prints the same 18 lines as an ordinary build.
- R6: the ordinary build prints `f 42`; the generated program prints `f 1`.
  The gate would accept this file (nothing about it shows in the compiled
  module), so for a project that allows Mathlib this is the case that
  matters: a contributor has Lean's own API in reach.

## What this does not show

- **The gate.** `run.py` calls the exporter and the generator directly, on
  files written by hand. The same project goes through the bot, with the
  dependencies read-only to contributed builds, in `tests/test_mathlib.py`:

      RAVE_MATHLIB_PACKAGES=WORKDIR/project/.lake/packages \
          python3 -m unittest discover -s tests -p test_mathlib.py

  About 14 minutes. Not covered there or here: the attributes Mathlib adds
  (`@[simps]`, `@[to_additive]` and others), which the gate's extension list
  does not know (DESIGN.md §12 item 10).
- **Size.** Every module in scope is linked, used or not, so a program is
  139 to 171 MB. Linking only what the program reaches would need the
  generator to work out which modules those are.
- **Proofs that reach far into Mathlib.** The largest export here is 36 MB
  and 8,100 declarations. A proof resting on analysis or algebra several
  layers up will be larger; how the judge's time grows was not measured.
- **Trust in Mathlib's code.** Mathlib's compiled code, including its own
  `implemented_by` and `extern` declarations, is linked as it comes from the
  cache. A dependency is trusted as a whole (DESIGN.md §6.6).
