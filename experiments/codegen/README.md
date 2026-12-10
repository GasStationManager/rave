# Experiment: build the program from the checked modules alone

**Superseded.** What was built instead is `rave-gen` (`RaveGen.lean`,
DESIGN.md §6.6): it generates a program from a text export of the checked
terms, not from compiled modules, and takes no attribute or compiler table
from a contributor at all. This directory is kept as the record of the
experiment; its question is no longer open.

Question (DESIGN.md §12 item 6): can the program for a root be produced in a
process that runs no contributor code and reads nothing a contributor's build
wrote except the compiled modules the kernel check also reads?

Run `./run.sh` (Lean 4.36.0 through elan, about half a minute after the first
build).

## What it does

`project/` is a small project built with Lean's separate code generation
(`compiler.postponeCompile`, files in the module system).

- `Lib/Code.lean`: honest code. Structures, an inductive type, structural,
  well-founded and mutual recursion, `Except`, a `for` loop, a type class,
  `StateM`, a derived `DecidableEq`.
- `Lib/Evil.lean`: five functions that each return `n + 1` in the kernel,
  with one attempt each to make the compiled function return 42.

`regen.py` copies the three `.olean` parts of each module into an empty
directory, runs the code generator on each module in dependency order,
compiles the C and links. It reads no `.ir`, `.ir.sig`, `.c` or object file
from the build.

`gen/make.py` writes the code generator used: the toolchain's own
`LeanIR.lean` with two changes, so that it loads full code-generation data
for imported modules instead of signatures only.

## Results

The regenerated program prints the right values for all of `Lib/Code.lean`.
For the five forgeries:

| | forgery | regenerated program | what refuses it |
|---|---|---|---|
| e1 | compiled code stored through the compiler's table | 1 (ignored) | nothing needed: the modules carry no compiled code in this mode |
| e2 | a `csimp` entry added without its theorem | 42 | extension rule (§4.5): `Lean.Compiler.CSimp.ext` has an entry |
| e3 | declaration removed from the list to compile | 1 (compiled anyway) | nothing needed here |
| e4 | hand-written `_unsafe_rec` copy | 42 | the copy check (§6.6) |
| e5 | `implemented_by` | 42 | extension rule: `Lean.Compiler.implementedByAttr` has an entry |

So what the generator takes from a contributor is the module's declarations
and its extension entries, and the three forgeries it honours are ones the
gate's existing rules are meant to refuse. The gate has not been run on
these modules: the probe is on Lean 4.35 and does not read module-system
files yet.

The stock `leanir` of 4.36.0 and 4.37.0-rc2 cannot compile most code that
calls the core library: of nineteen common list, array and string operations
(`ops.txt`) it compiles three, failing with `Unknown constant` on helper
functions the compiler generated inside `Init`. The changed generator
compiles all nineteen.

## Not shown

- Which extension entries on the allow-list the generator reads, and whether
  each can change what the code computes (pattern-matching information,
  instances, structure information, inlining attributes, the options stored
  with each declaration to compile). This needs an audit, entry by entry.
- Anything about performance of the generated code against an ordinary
  build.
- That the changed generator is right to load what it loads. It is a
  two-line change to an experimental tool whose option is described as
  internal.
