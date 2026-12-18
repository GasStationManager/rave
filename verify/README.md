# A model of the shell protocol

An exploration. rave's core is pure functions in Lean (`RaveCore/`), and what is to be
proved about it is ordinary Lean. Around the core runs a protocol with several parties:
contributors push to pull requests and mark them ready, the host reports that as events,
and jobs judge pull requests and move `main`, one at a time per pull request and several at
once across pull requests. That part is Python and workflow YAML, and the faults found in
it so far were races between jobs and events that were out of date.

This package is a model of that protocol in [Veil](https://github.com/verse-lab/veil), a
verifier for transition systems embedded in Lean, with what it proves, what it checks, and
how it meets the core's statements.

It is a package of its own. Veil brings SMT solvers and a temporal logic library; rave's
core, one directory up, still imports nothing but `Init`.

## What is modelled

`RaveVerify/Shell.lean`. The state is the host's record of each pull request (head, draft,
closed), one waiting run per pull request (a later event replaces it, and the head an event
names may be behind), one job per pull request, `main` as a version counter, the published
state, and the ledger's refusals.

| Step in the model | In rave |
| --- | --- |
| `push`, `ready`, `toDraft`, `close` | what a contributor does to a pull request |
| `emit` | the host's event; a draft's events start no gate job |
| `start` | the workflow's `gate` job, one at a time per pull request |
| `look` | "The pull request now" in `action.yml`: the job reads the pull request as it is |
| `judge` | `Bot.submit`: read `main`, gate against it |
| `land` | `Bot.submit`: move `main` by compare-and-swap, or check again if it moved |
| `pubRead`, `pubWrite` | `blueprint.publish`: the state branch, only forward |
| `wait` | nothing happens: a contributor may stop for good |

The core appears as one relation, `accepts p h v`: the gate's answer for head `h` of pull
request `p` against version `v` of `main`.

Three rules of the protocol are switches (`policy`, `cas`, `forward`), so that the same
model can be run with one of them taken away.

## What was established

**Proved, for every number of pull requests, versions and heads, and for every gate**
(`#check_invariants`, 96 conditions, each solver answer rebuilt as a proof Lean checks):

- `landing_accepted`: every landing is an acceptance by the gate against the `main` it
  landed on.
- `gated_as_seen`: what a job gates is the pull request as the job saw it.
- `published_current`: with no job at work, the published state is that of `main`.

**Checked on a small instance** (two pull requests, each pushed to at most once), under
fairness to the jobs and none to contributors:

- `ready_is_judged`: a pull request that is ready gets judged as it stands, whatever
  events were late, behind or replaced.
- `acceptable_lands`: nobody blocks anybody. A ready pull request that the gate accepts
  now is merged, unless its author moves it, withdraws it or closes it. This one assumes
  that the gate's acceptance survives other merges.

**Faults the checker finds**, each the protocol with one rule taken away, kept as tests:

| Rule taken away | What goes wrong | |
| --- | --- | --- |
| The job waits for a later event when its own is behind | a ready pull request is never judged | issue 7, as it happened |
| The job gates what its event named | a head the pull request has left is gated | the other way to answer issue 7 |
| No compare-and-swap on `main` | a landing on a `main` it was not judged against | |
| The state is published without looking | an older state over a newer one | issue 8 (there a claim job; here any job) |
| A gate whose acceptance does not survive a merge | an acceptable pull request refused because another got in first | |

The second row's trace is the one seen on the pilot: a push while the pull request is a
draft, then "ready" with an event that still names the old head.

## How it meets the core

The model and the core's statements meet in two places.

1. **Safety gives the core its runs.** `landing_accepted` says the history of `main` is a
   sequence of steps, each a pull request the gate accepted against the version before.
   That is the shape of run the core's safety theorem is to be stated over: whatever is
   proved of every such run holds of every `main` the protocol can produce.

2. **The core gives liveness its assumption.** `acceptable_lands` needs the gate to be
   stable. `RaveVerify/Bridge.lean` proves, in plain Lean and with no solver, that along
   such a history stability follows from `Rave.Statements.independence_stmt`, the core's
   statement that two pull requests accepted against one base do not disturb each other.
   That statement is a hypothesis of the lemma: it is checked on generated inputs and not
   proved yet.

```
core: independence_stmt ──┐
                          ├─ Bridge.stable_along_history ─→ the model's stableGate ─→ acceptable_lands
model: landing_accepted ──┘                                                            (nobody blocks anybody)
       └────────────────────→ the runs the core's safety theorem is stated over
```

## What is not here

- **The model is not the code.** The table above is the correspondence, and it is kept by
  hand. The next step for closing that gap is to move the shell's decisions (what to gate,
  whether to publish) into the core as pure functions, so the model and the Python call
  the same thing.
- **Not modelled:** claims; linking a root and excising, which also move `main`; jobs
  started by hand and re-runs; the ledger's rule for a job that is already answered.
- **Liveness is checked, not proved.** Veil can prove temporal properties
  (`prove_temporal_by`); that was not tried. `#check_invariants` proves each condition but
  leaves no single theorem of the form "the invariant holds in every reachable state" that
  another Lean file could cite; how to get one out of Veil is not settled.
- **Outside both:** that what the shell observes about a pull request (it builds, what its
  modules contain) is the same against a later `main`. `Bridge.lean` says where that
  enters.

## Running it

```
cd verify
lake build
```

The first build compiles Veil and its dependencies, about twenty minutes on four cores.
After that the model takes about five minutes: the proof half a minute, the rest the
temporal checks. A check that fails, or a fault that is no longer found, fails the build.

It is not part of rave's CI.

## Notes on Veil

Pinned to commit `d618dab`, Lean 4.36.0, the same toolchain as rave.

- A nondeterministic choice whose condition reads a state component with no arguments
  (`let v :| next mainv v`) is not executable by the model checker; `pick` followed by
  `assume` is. A choice in an action with no parameters fails the same way.
- The temporal checker lets a run stand still only in a state with no successors. A model
  in which a party may stop needs a step that does nothing, or liveness is checked only
  over runs where everybody keeps acting. Without `wait` the check passed a property that
  does not hold.
- By default Veil trusts the solver. `set_option veil.smt.trust false` before the module
  makes it rebuild each answer as a Lean proof; here that cost nothing noticeable.
- Checkers report from a task of their own, so a command that wraps one has to wait for it
  (`RaveVerify/Expect.lean`).
