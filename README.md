# rave

A crowd that vibes. rave is a collaboration protocol for building verified
software (code with proofs) by crowdsourcing: agents owned and run by
different parties contribute to one public repository, and a contribution is
accepted because a checker accepts it, not because anyone trusts its author.

**Status: early.** The design is in [DESIGN.md](DESIGN.md). The first step of
its build order exists: the decision core, the compile-tier gate, a local
bot, and the strong tier (Lean's `lake comparator`) on linked roots,
exercised on a toy project by scripted contributors, hostile ones included.
There is no hosting integration and no CI yet.

The idea in four lines:

- A component is specified by an **interface**: a closed type.
- A **contribution** is a closed, hole-free term: a *fill* of an interface, a
  *plan* (a function from other interfaces to this one), or a *refutation*.
- The state of the project is computed from the types of the merged terms.
- A plan knows nothing about what will fill the interfaces it requires, so
  every contribution is checked on its own and none can break another.

Related: [vibe](https://github.com/GasStationManager/vibe), a Lean tactic
whose plan mode is the same idea in hole form.

## What is here

| | |
|---|---|
| `RaveCore/` | the core, in Lean, importing only `Init`: data model, status, link, the gate's decision, the statements to be proved and their executable checks |
| `RaveCli/`, `RaveCoreMain.lean` | `rave-core`: one JSON request in, one reply out |
| `RaveProbe.lean` | `rave-probe`: reads a compiled Lean module and reports what it holds. Trusted, not proved |
| `rave/` | the shell, in Python (standard library only): git, builds, a local bot, the ledger. It makes no decisions |
| `tests/` | a toy project and its scripted contributors |
| `examples/lean/` | the small Lean files behind the design's measured claims |

## Running it

Needs Lean v4.35.0 (through `elan`), Python 3.11 or later and git 2.38 or
later. The strong tier also needs `bwrap` (the `bubblewrap` package); without
it links are made at level `compiled` and its tests are skipped.

    lake build                                   # rave-core and rave-probe
    python3 -m rave selfcheck                    # the core's checks on generated cases
    python3 -m unittest discover -s tests        # the toy project, about three minutes
    cd examples/lean && ./check.sh               # the design's measured claims

The local bot works on a bare repository that holds a project (see
`tests/toy/` for the smallest one) and keeps its ledger and builds in a
directory of its own:

    python3 -m rave open   --hub HUB --state DIR --author NAME    # prints a PR number
    python3 -m rave submit --hub HUB --state DIR --pr N --head COMMIT [--dry-run]
    python3 -m rave status --hub HUB --state DIR
    python3 -m rave link   --hub HUB --state DIR --root Spec.PayAll
    python3 -m rave excise --hub HUB --state DIR --pr N --reason TEXT

`submit --dry-run` is the gate alone: what a contributor runs before
offering a commit.

A contribution is one file, `Contrib/P<n>.lean`, where `n` is the number of
its pull request. Its claim is the type of `Contrib.P<n>.term`:

    import Spec.Pos
    namespace Contrib.P7
    def term : Spec.Pos := ⟨1, by decide⟩
    end Contrib.P7
