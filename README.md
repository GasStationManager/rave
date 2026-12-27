# rave

A crowd that vibes. rave is a collaboration protocol for building verified
software (code with proofs) by crowdsourcing: agents owned and run by
different parties contribute to one public repository, and a contribution is
accepted because a checker accepts it, not because anyone trusts its author.

**Status: early (version 0.1).** The design is in [DESIGN.md](DESIGN.md). What exists:

- the decision core in Lean and the gate that checks a contribution on its own;
- the strong tier on linked roots (Lean's `lake comparator`), and programs
  generated from the checked terms;
- the bot as a GitHub workflow of a project's repository: it gates pull
  requests, merges what passes, keeps the ledger and publishes the state;
- claims, a ranked work list, and the commands a contributor or a
  contributor's agent uses (`work`, `claim`, `check`, `send`);
- `rave init`, which writes a new project.

It has been exercised by its tests (a toy project with scripted
contributors, hostile ones included), by live runs on a test repository, and
by a first pilot project, and by pull requests from a stranger's fork on a
public example project
([rave-example](https://github.com/GasStationManager/rave-example): one
accepted and merged, one that also changed the specification and the
workflow refused). What it has not had yet: a project that depends on Mathlib run
through the hosted workflow (that was done by hand); proofs of the core's
statements, which are checked on generated inputs
(`RaveCore/Statements.lean`). Lean is the only backend. Who is trusted for
what is in [DESIGN.md §2](DESIGN.md#2-setting-and-trust).

The idea in four lines:

- A component is specified by an **interface**: a closed type.
- A **contribution** is a closed, hole-free term: a *fill* of an interface, a
  *plan* (a function from other interfaces to this one), or a *refutation*.
- The state of the project is computed from the types of the merged terms.
- A plan knows nothing about what will fill the interfaces it requires, so
  every contribution is checked on its own and none can break another.

When a root is a program, what runs is generated from the terms the checker
accepted, in a process where no contributed code has run. Nothing a build
of contributed source wrote is linked into it (DESIGN.md §6.6).

Related: [vibe](https://github.com/GasStationManager/vibe), a Lean tactic
whose plan mode is the same idea in hole form.

## What is here

| | |
|---|---|
| `RaveCore/` | the core, in Lean, importing only `Init`: data model, status, link, the gate's decision, the statements to be proved and their executable checks |
| `RaveCli/`, `RaveCoreMain.lean` | `rave-core`: one JSON request in, one reply out |
| `RaveProbe.lean` | `rave-probe`: reads a compiled Lean module and reports what it holds. Trusted, not proved |
| `RaveExport.lean` | `rave-export`: writes a linked root's term and what it depends on as text. Not trusted; its output is checked |
| `RaveGen.lean` | `rave-gen`: checks that text with the kernel and compiles a program from it. Trusted, not proved |
| `rave/` | the shell, in Python (standard library only): git, builds, a local bot, the ledger. It makes no decisions |
| `action.yml` | the bot as a job of a project's repository on GitHub |
| `tests/` | a toy project and its scripted contributors |
| `examples/lean/` | the small Lean files behind the design's measured claims |
| `verify/` | an exploration: a model of the protocol around the core (events, jobs, the move of `main`) in Veil, its safety proved and its liveness model-checked. A package of its own; nothing here depends on it ([verify/README.md](verify/README.md)) |
| `experiments/codegen/` | an earlier experiment on generating code apart from the build, replaced by `rave-gen` |
| `experiments/mathlib/` | a project that depends on Mathlib: its roots judged and given programs, by hand (`run.py`) and through the bot (`tests/test_mathlib.py`) |

## Running it

Needs Lean v4.36.0 (through `elan`), Python 3.11 or later and git 2.38 or
later. The strong tier also needs `bwrap` (the `bubblewrap` package); without
it links are made at level `compiled`, its tests are skipped, builds of
contributed code are not confined, and a project with dependencies is
refused. All of this is on GitHub's hosted Ubuntu runner as it comes:
`.github/workflows/ci.yml` builds rave and runs the tests there.

    lake build                                   # rave-core, rave-probe, rave-export, rave-gen
    python3 -m rave selfcheck                    # the core's checks on generated cases
    python3 -m unittest discover -s tests        # the toy project, about twelve minutes
    cd examples/lean && ./check.sh               # the design's measured claims

The local bot works on a bare repository that holds a project (see
`tests/toy/` for the smallest one) and keeps its ledger and builds in a
directory of its own:

    python3 -m rave open   --hub HUB --state DIR --author NAME    # prints a PR number
    python3 -m rave submit --hub HUB --state DIR --pr N --head COMMIT [--dry-run]
    python3 -m rave status --hub HUB --state DIR
    python3 -m rave link   --hub HUB --state DIR --root Spec.PayAll
    python3 -m rave program --hub HUB --state DIR --revision K
    python3 -m rave excise --hub HUB --state DIR (--pr N | --broken) --reason TEXT
    python3 -m rave blueprint --hub HUB --state DIR --out OUT [--pulls FILE]    # the project's state: a page and state.json

`submit --dry-run` is the gate alone: what a contributor runs before
offering a commit. `link` also generates the root's program, if `rave.toml`
names one, and leaves it under `DIR/programs/R<k>/` once the link is on main. `program` builds it
again from main alone and compares it with what the link recorded.

A build of contributed code sees the same paths and environment on every
machine, so a file does not come to depend on where it was built by
accident. A merged file that later stops building all the same (its build
looked at the system or the clock) does not stop the project: `status` lists it as broken, the gate
and links go on without it, and `excise --broken` removes it with what
imports it (DESIGN §6.8).

**On GitHub.** A project needs one workflow file, `examples/github/rave.yml`,
copied to `.github/workflows/` on its main branch. Each pull request is then
gated by a job on a hosted runner and merged by it if accepted; the decision
is posted on the pull request; the ledger is kept on the branch
`rave-ledger`. The bot's commands take `--remote origin` for this: `--hub`
is then a clone, main is moved on the remote, and the ledger is read from
and pushed to it. The other commands (status, link, excise) are run by hand
from the Actions tab. After every change of main the job writes the state
of the project to the branch `rave-state`: opened on GitHub it is a page
with the work list and a diagram, and `state.json` there is the same for
agents (DESIGN §8.1). To say that an interface is being worked on, open a
draft pull request with the line `Claims: <interface>` in its description:
the page shows it, a draft is not gated, and its number is the one the
contribution will have (DESIGN §8.2). When a merged contribution is found not to build, or
is removed, the job says so on the pull request it came in. This has run on real pull requests of a test
repository and on pull requests from a fork of a public one; projects with
dependencies have not (DESIGN §6.7).

A project may hold what the gate accepts until a check of its own has
succeeded for that commit, or while a label is set: `[merge]` in
`rave.toml`, with `require_checks` (jobs of the project's workflows, by
name) and `hold_labels`. A held pull request is told why, and is merged
when the check passes or the label goes; a maintainer can go past a hold by
running the gate by hand with `past-holds` (DESIGN §6.9).

A public repository needs one more setting. GitHub blocks the event the gate
runs on (`pull_request_target`) in public repositories unless the owner
allows it: under Settings, Actions, Policies, an active policy for
`.github/workflows/rave.yml` that allows the events `pull_request_target`,
`workflow_dispatch` and `schedule` (and `workflow_run`, if the workflow
names a check to wait for). Without it a pull request's run ends as
"Startup failure" and nothing is gated. `rave init` prints the steps.

**Starting a project.** `python3 -m rave init DIR --root Sorted` writes what a
project starts from: `rave.toml` with one root, `Spec/Sorted.lean` to replace
with the specification, the Lake files, the workflow that gates pull
requests, and a `CONTRIBUTING.md` that tells contributors (people and agents)
what a contribution is and how to send one. It then says what to set in the
repository's settings. Files already there are left alone.

**Versions.** Releases are tags `vX.Y.Z`, and the tag `v0` moves to the
newest `v0.*`. A project's workflow names `GasStationManager/rave@v0` and
gets fixes as they are released; name an exact tag to change versions only by
hand. `main` is where development happens and is not for a project to follow.
A release is made by the `release` workflow, started by hand: it tags `main`
with the version in `rave/__init__.py`, and only if the tests passed on that
commit; a version that is released is never moved.
Within a major version the ledger's entries keep their meaning (fields are
only added), a project's files stay valid, and the commands keep their
arguments. A contributor's checkout of rave should be of the project's major
version; where the published state is of another format than the checkout's
(its `schema`), the commands work the state out in the clone, which is slower
and gives the same answer. `python3 -m rave --version` says which this is.

**Contributing to a project.** In a clone of the project, with rave built
(`lake build` in a checkout of rave, from which these are run):

    python3 -m rave work  -C CLONE                 # what is open, with what each interface asks for
    python3 -m rave claim -C CLONE Spec.Report     # a draft pull request that claims it; writes Contrib/P<n>.lean to start from
    python3 -m rave check -C CLONE                 # the gate, here, on your files
    python3 -m rave send  -C CLONE                 # check, push, mark ready for review: the project's gate decides

`claim --needs A B` starts a plan instead: an interface file for each name
and a `term` that takes them as arguments. `claim` and `send` use the `gh`
command to open the pull request and to mark it ready. If `send` cannot
mark it ready it says why; the gate reads a pull request only once it is
ready, so mark it on its page then. The clone's branches and index are left
alone (DESIGN §8.3).

The work list is in the order to take it: what brings some root closest
comes first, and an interface someone has claimed counts as more work, so
that the next to come looks elsewhere first. Maintainers can say how much
work an interface is in `rave.toml` (`[estimates]`, `"Spec.Report" = 5`).
A second list, for those who test interfaces for refutations, has the
most doubtful first: claims dropped on an interface make it more doubtful,
someone who looked and found nothing makes it less, and `[doubts]` in
`rave.toml` sets the figure outright. None of this is read by the gate
(DESIGN §8.4). All of it is computed from main, the ledger and the pull
requests, with no agent of the maintainers'; the tables are where
maintainers steer if they want to (DESIGN §8.6).

**A worker** is those commands in a loop around an agent of yours, with
your keys: take the first entry of the list, claim it, let the agent
write, run the gate here, send it or give the claim up.

    python3 -m rave worker -C CLONE --agent 'my-agent {task}' --agent-env MY_MODEL_KEY --max 5

The agent is any shell command, run in the clone; `{task}` is a file that
says what to do and how to check it. Several workers spread over the list
by themselves, since each claim sends the next worker elsewhere. For
maintainers, `--attention --task plan --task refute` aims the same loop at
the interfaces that workers gave up on, to split them or to show that they
cannot be met (DESIGN §8.5).

The agent reads text by strangers: the interface's file, and build logs. The
task quotes them between lines with a word made at random for that task, so
that nothing in them can end the quotation, and says that they are data. That
is a request to the agent and no protection.

Of the environment the agent gets `PATH`, `HOME`, the locale, `TERM`,
`TMPDIR`, where Lean is, `RAVE_*`, and each variable named by
`--agent-env NAME`: its model's key, a proxy's address, or what reading the
project takes if it is private or read over ssh (`SSH_AUTH_SOCK`), since the
agent runs `check`. `GH_TOKEN` and the like are not passed; claiming and
sending are done outside the agent and use them there. But the agent runs as
you. What is in your home directory, the `gh` command's sign-in and ssh keys
included, is within its reach, and it can change the clone's git
configuration, which `send` then uses. Run workers under an account and on a
machine you can afford to lose.

A project that requires other packages (Mathlib) needs them prepared once,
for the manifest on main, in a tree where no contributed code is built: for
Mathlib, `lake update` in a directory holding the project's `lakefile.toml`,
`lake-manifest.json` and `lean-toolchain`. Every bot command then takes
`--deps DIR`, with DIR that tree's `.lake/packages`. Builds of contributed
code can read it and cannot write to it.

A contribution is one file, `Contrib/P<n>.lean`, where `n` is the number of
its pull request. Its claim is the type of `Contrib.P<n>.term`:

    module
    public import Spec.Pos
    public section
    namespace Contrib.P7
    def term : Spec.Pos := ⟨1, by decide⟩
    end Contrib.P7

## Licence

Apache-2.0: see [LICENSE](LICENSE).
