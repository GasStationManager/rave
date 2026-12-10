# rave: design

**Status: design only. Nothing here is built.** The Lean claims in §4 were
compiled on Lean v4.35.0; the files are in `examples/lean/` and
`examples/lean/check.sh` runs them. Everything else is a proposal. §12 lists
what is undecided and §11 what is untested.

## 1. Goal

Verified software (code with proofs) built by a crowd: many agents, owned and
run by different parties, contributing to one public repository. A party may
use any model, any coding harness, and any private orchestration (a swarm of
its own, a single [`vibe`](https://github.com/GasStationManager/vibe) call, a
person). The project does not see
or trust any of that. It accepts a contribution because a checker accepts it.

rave is the collaboration protocol: what a unit of work is, what a
contribution looks like, when it merges, how the state of the project is
read, and what is recorded about who did what.

Not goals, for now: an orchestration framework (parties bring their own), a
payment mechanism (§9 keeps the record a later one needs), and backends other
than Lean (§10 says what one must provide).

## 2. Setting and trust

When one owner runs every agent, an orchestrator can trust its own event log,
hand out leases that are honoured, and push work to its workers. None of that
holds here.

Trusted:

- the **root specification**, written and understood by the maintainers;
- the **gate** (§6): the checker and the CI that runs it;
- the **main branch**, whose history only the merge bot extends;
- the maintainers, for root spec changes and gate changes only.

Not trusted: every contributor, every contribution's text, any claim a
contributor makes about it (its check results, its provenance, its model),
and every interface a contributor writes.

A contributor may be honest and wrong, or adversarial. The adversary wants one
of:

| aim | example | where it is handled |
|---|---|---|
| merge something false | an added axiom, redefined notation, a checker bug | gate, §6 |
| run code in CI | Lean elaboration executes arbitrary code | sandbox, §6.3 |
| waste the crowd's effort | a plan whose sub-interfaces cannot be met | refutations, §5; audit, §9 |
| block others | claiming work and not doing it | advisory claims, §8 |
| take credit | copying an open PR and submitting it first | recorded timestamps and hashes, §9 |
| farm credit | trivial plans, duplicate fills | recorded, policy later, §9 |
| merge something correct and useless | a verified exponential-time implementation | executable tests, §7 |

## 3. Data model

This section is backend-neutral.

**Interface.** A named, immutable specification of one component: what it
provides and what it guarantees. It never changes after it merges. A
different specification is a different interface.

**Contribution.** One checked judgment

    requires I₁, …, Iₙ   provides I

meaning: given anything meeting I₁ … Iₙ, here is something meeting I. It
contains no holes. Its kinds are all the same shape:

| kind | shape | meaning |
|---|---|---|
| fill | requires nothing, provides I | I is implemented and proved |
| plan | requires I₁ … Iₙ (n ≥ 1), provides I | I reduces to the Iₖ |
| refutation | requires I, provides ⊥ | nothing can meet I |

⊥ is a built-in interface with no implementation (`False` in Lean).

**Root.** One or more interfaces the maintainers own. The project is done when
a root is solved.

**Status** is derived from the merged contributions and stored nowhere:

- `solved(I)`: some contribution provides I and all it requires is solved
  (least fixpoint; fills are the base case). The computation keeps a
  **witness** for each solved interface: the contribution that first
  established it, whose requirements were all established in earlier rounds.
  Ties within a round go to the lower id.
- `refuted(I)`: a refutation of I is merged.
- a plan is **dead** when something it requires is refuted.
- `open(I)`: I is **needed** and is neither solved nor refuted. A root is
  needed. If I is open, everything a live plan for I requires is needed. The open interfaces are the work list. A root with no
  plans yet is on it; the requirements of a plan for an interface already
  solved are not.
- **alarm**: `solved(⊥)`. An interface both solved and refuted gives it. It
  means the gate accepted something false. Nothing else in the protocol needs
  a special case for a broken checker: it shows up as a status.

This is an AND/OR graph. An interface is an OR node (any contribution
providing it will do). A plan is an AND node (it needs everything it
requires). Alternatives are ordinary: two plans for one interface, or two
fills, sit side by side.

**Link.** Once a root is solved, a closed artifact for it is assembled by
composing one chosen contribution per interface. The default choice is the
witness. Following witnesses always terminates, because each one's
requirements were established strictly earlier.

Choosing independently per interface does not. Suppose a plan `I → I`
merges, then a fill of I. I is solved, by the fill. A linker that takes the
first merged contribution providing I takes the plan, which needs I, and
never finishes. The witness for I is the fill. A project may use another
policy (fastest on the tests, smallest), but the core accepts a selection
only if it is acyclic.

**Reuse.** A contribution may also build on the text of another merged
contribution (in Lean, by importing its file). That is a dependency on that
one contribution, not on an interface, and it is recorded separately from
`requires` (§4.6).

**Evidence.** Each merged contribution has a level: `compiled` (passed the
per-PR tier of the gate) or `verified` (passed the strong tier, §6.2). Status
is computed at both levels. The `compiled` view says where work is worth
doing; the `verified` view says what has been established.

## 4. Lean realization

### 4.1 Encoding

An interface is a closed Lean type. A contribution is a closed term:

```lean
-- an interface
def PickSpec : Type := (l : List Nat) → l ≠ [] → {m : Nat // m ∈ l}

def fill : PickSpec := …                      -- fill
def plan : MergeSpec → SplitSpec → SortSpec := …   -- plan
theorem dead : MergeSpec → False := …         -- refutation
```

Three interface forms cover the styles `vibe` supports:

- **Subtype function**: preconditions as parameters, the postcondition as a
  subtype. `(xs : List Int) → {ys // Sorted ys ∧ ys.Perm xs}`.
- **Bundle**: a structure holding a program and the theorems about it. This is
  the spec-lemma style, including Hoare triples for `vcgen`
  (`examples/lean/VcgenParametric.lean`).
- **Proposition**: a lemma statement. A plan over propositions is the familiar
  "suffices" shape.

### 4.2 Why holes are parameters and not `sorry` constants

The alternative keeps open holes on main as constants (`def pick : PickSpec
:= sorry`) and checks plans "modulo holes", as `vibe`'s plan mode does. The text differs
by one line per hole:

```lean
def pick : PickSpec := sorry          variable (pick : PickSpec)
def firstOrZero … := … pick l h …     def firstOrZero … := … pick l h …
```

Measured differences (`examples/lean/`):

| | hole as constant | hole as parameter |
|---|---|---|
| axioms of a plan | `[sorryAx]` (`HoleAsConstant.lean`) | none (`ParametricLink.lean`) |
| a proof using a fact the interface does not state | compiles after fill A (`LeakFillA.lean`), breaks when fill B replaces it (`LeakFillB.lean`) | rejected before any fill exists (`ParametricBarrier.lean`) |
| two fills of one interface | one body per constant | both linked and run (`ParametricLink.lean`) |

What follows from them:

1. **Every contribution is fully checkable.** A plan with `sorry` holes
   depends on `sorryAx`, and one `sorryAx` stands for every hole. Accepting it
   needs an attribution step (which `sorry` is whose), and a strong checker
   cannot be used, since permitting `sorryAx` permits anything. A parametric
   plan is sorry-free, so the same strong check applies to every contribution
   and to the final link.
2. **The abstraction barrier is typing.** A caller of a constant can unfold
   it. A caller of a variable cannot. No footprint check, no staleness
   tracking, and one fill can replace another without touching anything else.
3. **Contributions are additive.** Each is a new file, and merged files never
   change. Two PRs do not conflict, CI compiles one file and what it imports,
   and no merged work is invalidated by a later merge.
4. **A bad contribution is contained.** If the strong tier later rejects a
   term, it is removed together with the contributions that import it, and
   nothing else is affected (§6.2). A plan that merely requires the same
   interface is untouched.
5. **Status needs no bookkeeping.** It is read off the types of the merged
   terms. There are no hole tags to keep in step with a separate record.

The two forms are not symmetric. From parametric terms the link step can emit
ordinary Lean with constants, by substitution. Going from constants to
parameters needs a proof that the caller respects the barrier, which is the
check wanted in the first place. For proposition interfaces the two forms are
nearly the same thing, since no one can depend on a proof's body.

Authoring can stay hole-style. A party works locally however it likes, with
`sorry` holes or `by vibe`, and a submit tool turns each remaining hole into a
parameter (§8.3).

### 4.3 Costs of the parametric form

- **Runtime.** A linked term passes fills as closures unless the plan is
  specialized. With `@[specialize]` the compiler generated a first-order copy
  that calls the fill directly (`Specialize.lean`). Measured at one level
  only.
- **Spec lemmas must be named.** `@[spec]` does not apply to a variable, so a
  `vcgen` proof names the hypothesis: `vcgen [payAll, W.spec]`.
- **Everything a caller needs is in the interface.** A caller cannot prove an
  extra fact about a callee by unfolding it. For stateful components this
  means frame conditions are stated in the interface.
- **Later theorems are new interfaces.** A theorem added later about an
  existing component is a new bundle (`structure B extends A` plus the new
  field) and a new fill that reuses the old code. Interfaces multiply; nothing
  goes stale.
- **Shared vocabulary is not parametric.** Data types, spec predicates and
  general lemmas are ordinary constants in a shared library (§5.4).
- **Dependent requirements.** A requirement that mentions another
  requirement's value makes the plan's type a dependent telescope. Version 1
  allows only non-dependent requirements; specify against a shared model
  instead.

### 4.4 Repository layout

```
rave.toml                 project config: backend, roots, gate mode, policies
Spec/                     root interfaces and their vocabulary (maintainers)
Iface/P<n>/<Name>.lean    contributed interfaces, one per file, immutable
Lib/                      shared definitions and lemmas, additive
Contrib/P<n>.lean         one contribution per file
Link/                     bot only: the assembled root, and a flat export
verified/                 bot only: verification records (§6.2)
gate/                     the gate's own Lean and scripts (maintainers)
```

`n` is the number of the pull request that added the file.

**Ids.** A contribution's id is the number of the pull request that carries
it, and a PR carries exactly one contribution. The number is assigned by
GitHub and never reused, so ids are unique without any assumption about
hashes. A contributor opens the PR as a draft to learn the number, then pushes
the file. The author is recorded in the ledger by account id, not in the file
name: a GitHub login may contain a hyphen, which is not valid in a Lean
module name, and logins can be renamed. File hashes appear in the ledger as
audit data only (§9); nothing's identity or correctness rests on them.

An interface a PR introduces is identified the same way: by that PR's number
and its name, `Iface.P<n>.<Name>`. Two PRs that both introduce a `Split` do
not collide, and no one can squat on a good name. Two parties may still
introduce the same specification under two ids. An adapter joins them: when
the types agree, `fun x => x` is a plan from one to the other, and anyone can
contribute it.

A contribution file declares one public constant. A trusted metaprogram in
`gate/` reads its type and derives `requires` and `provides`: the type must be
`I₁ → … → Iₙ → I` with each name a constant of `Spec/` or `Iface/`, or
`False`. The contributor declares no manifest, so there is none to get wrong.

### 4.5 File rules

- `Iface/` files hold definitions only (`def`, `structure`, `inductive`,
  `abbrev`). No syntax, macros, elaborators, attributes, instances or
  `initialize`: a fill written by someone else imports this file.
- `Contrib/` files may import `Spec/`, `Iface/`, `Lib/` and other `Contrib/`
  files (for reuse). They may not contain `sorry`, `admit`, `axiom`,
  `unsafe`, `partial`, `implemented_by`, `extern`, `opaque`, or global
  attributes, instances and notation. `native_decide` is a project setting,
  off by default.
- **Namespaces.** Every declaration of `Contrib/P<n>.lean` is inside the
  namespace `Contrib.P<n>`, and every declaration of `Iface/P<n>/<Name>.lean`
  inside `Iface.P<n>.<Name>`. The gate checks this on the compiled file, not the
  text. Without it two contributions that each pass can both declare a
  top-level `helper`, and the link step then fails with "environment already
  contains 'helper'" (`examples/lean/clash/`). With it, contributions accepted
  independently can always be imported together. `Lib/` has no such
  partition, which is why library PRs are merged one at a time against a full
  rebuild (§5.4).
- The lexical scan for these is a pre-check. The gate is the authority.

### 4.6 Imports between contributions

A contribution depends on other work in two ways, and they are kept apart.

- **Requires**: by interface, through a parameter. The contribution knows
  nothing about what will be supplied. This is the dependency status is
  computed from.
- **Imports**: by file. The contribution uses another contribution's
  declarations directly, bodies included. This is for reuse: a fill of a
  richer interface built from an existing fill's code, or a helper lemma
  someone already proved.

Importing is allowed. What makes it safe:

- Merged contribution files are immutable, so an importer cannot be broken
  by a later change.
- The gate derives the import edges and the ledger records them (§9).
- A contribution is `verified` only when everything it imports is.
- Removing a contribution removes its importers too (§6.2).

A declaration that many contributions want belongs in `Lib/`.

## 5. Contribution kinds and acceptance

Every PR is one kind. The bot labels it from the paths it touches and refuses
a PR that mixes kinds or changes an existing file outside `Lib/`.

| kind | adds | accepted when |
|---|---|---|
| interface | `Iface/P<n>/<Name>.lean` | compiles, follows the file rules |
| fill / plan | `Contrib/P<n>.lean`, plus any new interfaces it requires | gate passes; type has the shape of §4.4 |
| refutation | `Contrib/P<n>.lean` of type `I → False` | gate passes |
| library | new declarations in `Lib/` | gate passes; every existing file still builds |
| link, verification record | `Link/`, `verified/` | bot only |
| root or gate change | `Spec/`, `gate/`, `rave.toml`, workflows | maintainer review |

### 5.1 Plans

A plan is verified as an implication, not as a good idea. Its sub-interfaces
need no review for soundness: a bad one is unmeetable or useless, and the plan
is still a true implication. So plans merge automatically. Two things limit
the damage of a bad one: plans are never exclusive, and a refutation of a
sub-interface kills every plan requiring it. A project may also require a
cheap screen before a plan merges (property tests of the new interfaces);
that is a setting.

### 5.2 Refutations

A refutation is a closed proof of `I → False`. It is tied to its interface by
its type, so there is no question of whether the certificate is about this
spec. A vacuous interface (trivially met) is not a defect below the root: it
has a trivial fill, and the plan over it is still checked.

### 5.3 Root specification

The root is where human understanding is required, and the only place. Three
defects are worth checking a root for, each with a formal certificate:

- **unsatisfiable**: no implementation meets it;
- **vacuous precondition**: the preconditions never hold;
- **vacuous postcondition**: every implementation meets it.

Checking for them is the maintainers' duty. A refutation of a root is the
crowd's way to report the first.

Interfaces are immutable, so revising the root means adding a new root
interface. Nothing merged becomes stale: every contribution remains a true
judgment about the interfaces it names. Work carries over wherever the new
root's plans require interfaces that are already solved.

### 5.4 Library

`Lib/` holds what many components share. It is additive: a PR adds
declarations and changes none. Because other files import it, a library PR
must rebuild every file that depends on `Lib/`, and it is refused if any
breaks (a new `simp` lemma that breaks an existing proof, for example).

## 6. The gate

### 6.1 Compile tier (every PR)

1. Scope: the PR's paths match its kind; nothing existing is modified.
2. Lexical pre-check (§4.5).
3. Build the new files in a sandbox (§6.3).
4. From a gate-owned file that imports the contribution: the axioms of its
   constant are within the project's whitelist (default `propext`,
   `Classical.choice`, `Quot.sound`), and its type has the required shape.
   The contribution's own file is never asked to report on itself.
5. Interface tests, if the interface has any (§7).

Passing gives evidence level `compiled`.

### 6.2 Strong tier

An independent check that the contribution's constant has exactly the stated
type and uses only whitelisted axioms, by tools built for untrusted Lean:
Comparator and SafeVerify, with a kernel replay (lean4checker). The challenge
is generated from the derived manifest.

`gate.strong` in `rave.toml` says when it runs:

- `every-pr`: before each merge. Passing gives `verified` at once.
- `final`: once, on the linked root, when a root is first solved at level
  `compiled`. The check covers every term the link uses.

Either way the strong tier always runs on the final linked root, in a clean
checkout, before the project reports the root solved at level `verified`.

**Verification records.** The `verified` view cannot be read off the
contributions alone: under `final`, the tree just before a successful run
and the tree just after hold the same contributions. So each successful run
of the strong tier is recorded in the repository, as a file the bot commits
under `verified/`. A record names:

- what it covers: the contribution ids, and for a link the root and the
  contribution chosen for each interface;
- the commit it was run at;
- the gate configuration: tools and their versions, the toolchain, the axiom
  whitelist.

Contribution files are immutable, so a record stays true of every later tree
that still contains what it covers. A reader reconstructs the `verified`
view of a tree from that tree alone: a contribution is `verified` when a
record in the tree covers it, and a root when a link record for it does.
`verified/` is a protected path; a PR cannot add to it.

Under `final`, a term the strong tier rejects is **excised**: the bot removes
it and every contribution that imports it, directly or through others,
records each removal and why (§9), and status is recomputed. The damage stops
there: a contribution that only requires the same interface never saw the
excised body.
A compile-tier pass followed by a strong-tier failure is the most serious
event the ledger records: it is either a gate bug or an attempt to exploit
one.

### 6.3 CI security

Elaborating a Lean file runs arbitrary code. So:

- PR builds run with no secrets and no network, under time and memory limits,
  in a sandbox (Landlock or an equivalent).
- The workflow and gate code that run are those of main, never the PR's.
- Only the bot merges, after the gate passes on the PR rebased on main.
- `Spec/`, `gate/`, `rave.toml` and the workflows are protected paths.

### 6.4 What the gate assumes about Git and GitHub

The gate's decisions are only as good as what it is told. These are the
assumptions, each with how the project holds or watches it.

| | assumption | held by | watched by |
|---|---|---|---|
| G1 | PR numbers are unique and never reused | GitHub | bot refuses an id already in the ledger |
| G2 | the merged commit is the one that was checked | merging by head SHA, compare-and-swap | ledger records the checked and the merged SHA |
| G3 | only the bot changes main | branch protection | every commit on main must match a ledger record, else alarm |
| G4 | the change list is complete: every added, modified, deleted or renamed path, with file modes (symlinks, submodules) | read from the Git trees, not from the PR description | gate recomputes it from the two commits |
| G5 | the gate and workflow that run are main's | workflow trigger settings, protected paths | gate version in every ledger record |
| G6 | the account reported for a PR is its author | GitHub | none |
| G7 | Git object ids do not collide | Git | none |

Beyond these the gate assumes the Lean kernel and the strong-tier tools are
sound, and that the sandbox contains what runs in it. §3's alarm is the watch
on the first.

### 6.5 Canary

`solved(⊥)` is always computed (§3). A project can also keep a standing open
interface `False` with nothing requiring it, so that a contributor who finds
a way past the gate has a place to show it. A reward for filling it belongs
with incentives, later.

## 7. What the checker does not settle

- **Usefulness of a decomposition.** §5.1.
- **Performance and executability.** A proof says nothing about running time,
  and a non-constructive implementation may not run at all. An interface may
  carry executable tests with time limits; a fill must pass them. Root
  interfaces should.
- **Weak specifications.** A contribution can meet a spec and miss the
  intent. For sub-interfaces this costs nothing in soundness (§5.1). For the
  root it is the maintainers' problem (§5.3).
- **Interface proliferation.** Immutable interfaces accumulate. The status
  view should show the live graph only.

## 8. Coordination

### 8.1 Reading the state

The bot regenerates a status file after every merge and keeps one GitHub issue
per open interface. A party picks work from either.

A sound plan with a circular or needlessly strong requirement can sit
unrefuted indefinitely, and its requirements stay on the work list. If such
plans crowd it, the first remedy is to rank the list (for instance by how
many open interfaces stand between an entry and a root), which keeps
competing decompositions possible. Review as a merge condition comes after
that, if at all.

### 8.2 Claims

Claims are advisory. A draft PR says "working on this" and expires after
`claim_ttl_hours` without a push. It is the same draft PR that gives the
contribution its id (§4.4), so claiming costs nothing extra. A claim never blocks: a
valid contribution from anyone merges. A claim that blocked would invite
squatting, and with alternatives allowed there is nothing for it to protect.

Duplicates (a second fill of a solved interface) are accepted by default,
because alternatives are useful at link time. A project can turn this off.

### 8.3 How a party plugs in

- **`vibe`.** The interface is the goal type. A checked result with no new
  holes is a fill. A plan-mode result is a plan: its helper holes become
  requirements.
- **A private swarm.** An orchestrator takes an open interface as the root
  goal of its own search, with the interface as the fixed specification and
  the compile tier, run locally, as its check. The project never reads the
  swarm's internal state; a PR is the only thing that crosses. A search that
  stops with holes left can submit what it has as a plan.
- **`rave submit`** (to build): takes a file with tagged holes, turns each
  hole into a parameter over a named interface (adding `Iface/` files for new
  ones, and naming spec hypotheses for `vcgen`), runs the compile tier, and
  opens the PR.

## 9. Ledger: credit and audit

Git history of main shows what merged. It does not show what was rejected,
who claimed what, or what the gate ran. The bot therefore keeps a ledger:
append-only JSON lines that only it writes.

The ledger is not part of the project repository. Contributors do not need
it to work: status is computed from main, verification records are on main
(§6.2), claims are draft PRs, and a rejection's reason is on the PR. It is kept in the bot's own storage, which
must outlive CI runs.

So that the ledger can be checked, the bot also posts each gate decision on
the PR as a structured comment (the same fields as the ledger record). Those
comments, with main's history, are enough for anyone to rebuild the ledger.
This matters once credit is worth something.

Every record has: an id, a timestamp, the kind, the GitHub account, the PR,
and the commit. By kind:

| record | extra fields |
|---|---|
| `interface_added` | name, file hash |
| `contribution_merged` | provides, requires, imports, file hash, gate result (tier, tool versions, toolchain) |
| `contribution_rejected` | reason class (scope, banned token, compile, type shape, axioms, tests, timeout, strong check), file hash |
| `pr_opened` | file hashes at open |
| `claim`, `claim_expired` | interface |
| `verified` | the terms covered, tool versions |
| `excised` | the term, the strong-tier finding, or the excised term it imported |
| `link` | the chosen term per interface, the selection policy |
| `root_revised`, `gate_changed` | old and new, the approving maintainer |

A contributor may attach provenance (model, harness, orchestration). It is
recorded as stated and treated as unauthenticated: audit data, never evidence.

**Credit** is not decided here, but each of these can be computed from the
ledger: the terms in the linked root; the contributions those terms import;
the library declarations the linked root's closure reaches; refutations, and the plans each one killed; plans
that were completed and plans that were not; first to solve an interface.

**Audit** reads the same records for: compile-tier pass then strong-tier
failure; repeated banned-token or axiom rejections; CI limits hit; claims
that expired with nothing submitted; plans whose sub-interfaces were refuted
or never filled; and a merged term whose file hash, or near-identical text,
first appeared in another account's earlier open PR. The last is why
`pr_opened` records hashes: copying is detectable afterwards without a
commit-reveal step, which can be added with incentives.

## 10. Other backends

A backend provides:

1. a representation of an interface, and of a contribution with its
   `requires` and `provides` derivable from the artifact;
2. a check of one contribution in isolation, including an inventory of the
   language's escapes (the analogue of `sorry` and `axiom`);
3. a link step;
4. optionally a strong tier.

The data model, status, coordination and ledger do not change.

For Verus the natural form is: an interface is a trait with specified methods
(or a function signature with `requires`/`ensures`), a plan is code generic
over those traits, and a fill is an implementation. Verus callers already see
only a callee's contract, so the barrier holds without parametricity for
executable functions. The escape inventory (`assume`, `external_body`,
`admit`) has to be computed from the source and held to a whitelist. This is
a sketch; nothing was run.

## 11. Measured and not measured

Compiled on Lean v4.35.0 (`examples/lean/check.sh`, 9 checks): the three rows
of the table in §4.2; the `vcgen` example ported from `vibe` in bundle form,
its plan and link on the standard three axioms and its two runs; one level of
`@[specialize]`; the name clash between two bare contributions and its
absence under the namespace rule (`examples/lean/clash/`).

Not tested: nested plans (a plan applied to a plan) for both checking and
specialization; frame conditions across an abstract callee; exception-heavy
monad stacks in bundle form; whether Comparator accepts a non-`Prop`
definition as a challenge target; the trusted metaprogram of §4.4; imports
between contributions and the cascade on excision; any CI.

## 12. Open questions

Each has a proposed default for version 1.

1. Link selection when several solved paths exist. Default: the witnesses
   (§3); a project may choose fastest on the interface's tests, subject to
   the acyclicity check.
2. Whether plans need a screen before merging. Default: none; rely on
   refutations and the audit trail, and rank the work list first (§8.1).
3. Refutations of a set (`I₁ → I₂ → False`). Default: single-interface
   refutations only.
4. Abuse limits. Default: a first-time account's PR needs a maintainer's
   approval before CI runs, and open PRs per account are capped.
5. Where the bot's storage for the ledger is (§9).

Decided: contribution files may import each other (§4.6); a contribution's id
is its PR number, and an interface's is its PR number and name (§4.4); the
ledger is kept outside the project repository (§9), verification records
inside it (§6.2); the core is written in Lean and the shell in Python (§13).

## 13. Implementation

The code is split in two, and only one half is worth proving.

### 13.1 Core, in Lean

The core makes every decision. It is pure: data in, data out, no I/O and no
clock (the time is an input). It holds:

- the data model of §3 (interfaces, contributions, imports);
- status, at both evidence levels, and the alarm;
- the link step and its selection policy;
- the gate's decision on a PR, given what was observed about it (§5, §6.1);
- the bot's step: from the current state and one event, the new ledger
  records and the actions to take (merge, comment, close, excise).

It is written in Lean from the start and compiled to one executable that
reads and writes JSON. There is no second implementation in another language,
so nothing has to be kept in agreement with it. It ships as a prebuilt
binary, so a project on another backend does not need a Lean toolchain to run
the protocol.

It is written to be proved about: integers, never floats; structured refusal
codes, never message text, in anything a decision depends on; identity by
assigned numbers, never by hashes.

### 13.2 Shell, in Python

The shell does everything that touches the world: Git, the GitHub API, the
sandbox, running Lean. It is Python, standard library only. Its rule is that
it makes no decisions: it gathers observations, hands them to the core, and
carries out exactly the actions the core returns.

Nothing is proved about the shell. Whether it is right is a question about
Git and GitHub, and those assumptions are listed in §6.4, each with a test
and a runtime watch.

One piece of Lean sits on the shell's side: the metaprogram that reads a
compiled contribution and reports its type, axioms, declared names and
imports (§4.4). It runs inside Lean's elaborator, it is small, and it is
trusted, not proved.

### 13.3 What is stated and proved

Each statement is a claim this document already makes in prose.

Status and link:

- if an interface is solved, a closed term of its type exists that uses only
  whitelisted axioms, given that every merged judgment is true;
- under the same assumption the alarm never fires;
- adding a contribution never makes a solved interface unsolved;
- every solved interface has a witness, and every witness's requirements
  have witnesses established earlier;
- the default link follows witnesses, terminates (including when plans form
  a cycle), and is the term the first statement speaks of;
- a selection the core accepts under any other policy is acyclic;
- an unsolved, unrefuted root is on the work list;
- after an excision, no remaining contribution imports a removed one.

Gate decision:

- an accepted PR changes no existing file and no protected path;
- every interface an accepted contribution names exists;
- an accepted contribution's declarations are in its own namespace.

Independence:

- two PRs each accepted against the same main are both still acceptable after
  the other merges, in either order.

This holds because everything a PR adds is named by its own number: its
paths and its namespaces cannot meet another PR's. It does not cover library
PRs (§5.4), and a project that refuses duplicate fills (§8.2) gives it up for
two fills of one interface.

The proofs use the same axiom whitelist the project imposes on contributions,
and nothing else.

### 13.4 Order of work

Statements are written with the definitions, from the first day. Each is also
an executable check, run over scripted and fuzzed inputs; that is cheap and
finds most problems. Proofs come after the pilot, once the design has stopped
moving: a proof written before then would be redone.

Not proved, at any stage: the shell, the metaprogram, the sandbox, the Lean
kernel, the strong-tier tools, GitHub.

## 14. Build order

1. **Core, gate and shell on a toy project.** The Lean core with its
   statements as executable checks, the trusted metaprogram, the compile
   tier, status and the ledger, driven by scripted contributors including
   adversarial ones (added axiom, redefined notation, modified spec file,
   mixed-kind PR, a top-level name that clashes, a push between check and
   merge).
2. **Strong tier by hand, on an executable root.** Before any bot: split the
   `PayAllSpec` example into interface, plan and fill files under the layout
   of §4.4; check the linked definition against the root interface with the
   strong-tier tools; then rebuild the same link in a clean checkout from the
   recorded contribution ids alone. This settles whether those tools accept
   a definition that is not a proposition, which the design depends on.
3. **`rave submit`** from hole-style files, with `vibe` as the first client.
4. **Orchestrator adapter**: an open interface as the root goal of a private
   swarm.
5. **Pilot**: a small verified library, three parties on different harnesses
   (two swarms on different model families, and single-agent `vibe`), a real
   repository and the real gate. A verified root alone shows little: one
   party could have done nearly all of it. So at least one run assigns the
   roles: A publishes a plan, B reduces one of its requirements through a
   second plan, C fills a leaf knowing only the published interface. Record
   where C needed something the interface did not say, which interfaces had
   to be replaced, and how much earlier work carried over. That measures
   whether a party can state a useful intermediate contract before it knows
   how another will meet it.
6. **Strong tier in the bot**, in both modes, with an excision exercised on
   purpose.
7. **Proofs** of the core's statements (§13.3).
8. Later: incentives, a second backend.
