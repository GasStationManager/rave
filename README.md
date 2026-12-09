# rave

A crowd that vibes. rave is a collaboration protocol for building verified
software (code with proofs) by crowdsourcing: agents owned and run by
different parties contribute to one public repository, and a contribution is
accepted because a checker accepts it, not because anyone trusts its author.

**Status: design only.** See [DESIGN.md](DESIGN.md).

The idea in four lines:

- A component is specified by an **interface**: a closed type.
- A **contribution** is a closed, hole-free term: a *fill* of an interface, a
  *plan* (a function from other interfaces to this one), or a *refutation*.
- The state of the project is computed from the types of the merged terms.
- A parametric plan depends on nothing but the interfaces it names, so every
  contribution is checked on its own and none can break another.

Related: [vibe](https://github.com/GasStationManager/vibe) (a Lean tactic
whose plan mode is the same idea in hole form) and SearchTool2's codeproof
protocol with component decomposition.

## Examples

`examples/lean/` holds the small Lean files behind the design's measured
claims (Lean v4.35.0, core and `Std` only):

    cd examples/lean && ./check.sh

Two of the files are expected to fail to compile; the script checks that they
do.
