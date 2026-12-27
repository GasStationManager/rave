# rave: design

**Status: the first two steps of the build order (§14) exist** and run on a
toy project: the core, the gate, a local bot, the strong tier on linked
roots, and programs generated from the checked terms (§6.6). The rest is a
proposal. The Lean claims in §4 are compiled on Lean v4.36.0; the files are
in `examples/lean/` and `examples/lean/check.sh` runs them. §11 lists what
was measured and what is untested, §12 what is undecided.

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
- `refuted(I)`: `⊥` follows from I and the merged contributions. A merged
  refutation of I is the shortest case; a refutation of something that
  follows from I is another (§5.2).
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
rave.toml                 project config: backend, roots, programs, gate mode, policies
Spec/                     root interfaces, their vocabulary, and the entry
                          point of each root that is a program (maintainers)
Iface/P<n>/<Name>.lean    contributed interfaces, one per file, immutable
Lib/P<n>/<Name>.lean      shared definitions and lemmas, immutable (§5.4)
Contrib/P<n>.lean         one contribution per file, immutable
Link/R<k>.lean            bot only: an assembled root (§5.5), with its
                          challenge C<k>.lean and judge configuration (§6.2)
verified/                 bot only: verification records (§6.2)
```

The gate's code is not in the project repository. It is this tool, at a
version the maintainers choose.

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

A contribution file declares the constant `Contrib.P<n>.term`, and beside it
whatever helpers it needs. The probe (§4.5) reads the constant's type from
the compiled file, and the core derives `requires` and `provides` from it:
the type must be `I₁ → … → Iₙ → I`, read as written with nothing unfolded,
each `Iₖ` the name of a root or of an interface on main or in the same PR,
and `I` one of those or `False`. `False` among the requirements is refused,
and so is a universe parameter or a type that mentions an earlier argument.
The contributor declares no manifest, so there is none to get wrong.

### 4.5 File rules

The rules are checked on the compiled module, not on its text. A file can
extend Lean's syntax as it is read, so no scan of the text can be relied on,
and the compiled module is what later files import. A separate program, the
probe, reads the `.olean` file and reports what it holds; the core decides.
Nothing the file's author wrote runs in the probe, with one guarded exception
(§6.6).

Every file is a Lean module: it starts with `module`, and what other files
may use is in a `public section` (with `@[expose]` if they need to unfold
it). A file without the header is refused.

For every new module:

- **Kernel replay.** Its declarations are checked again by the kernel, on top
  of its imports. A compiled file can hold a theorem the kernel never saw
  (`debug.skipKernelTC`); replay refuses it.
- **Declarations.** No `axiom`. No `opaque`, which rules out `partial`.
  Nothing `unsafe`, except two things the compiler makes itself, each
  confirmed: the copy of a recursive function (§6.6), and the function that
  numbers a type's constructors (`T.ctorIdx._impl`), which must be the
  compiler's own for a type the module declares.
- **Namespace.** Every declaration of `Contrib/P<n>.lean` is inside
  `Contrib.P<n>`, of `Iface/P<n>/<Name>.lean` inside `Iface.P<n>.<Name>`, of
  `Lib/P<n>/<Name>.lean` inside `Lib.P<n>.<Name>`. A private name must carry
  the module's own private prefix. Without this rule two contributions that
  each pass can both declare a top-level `helper`, and the link step then
  fails with "environment already contains 'helper'" (`examples/lean/clash/`).
  With it, modules accepted independently can always be imported together,
  and no contribution can add a name under the specification's namespace.
- **Extensions.** A module may add entries only to listed environment
  extensions. The default list is what a corpus of ordinary definitions,
  structures, derived instances, recursive functions and proofs touched: 45
  extensions on Lean 4.36.0 (`tests/corpus/Benign.lean`). Among them are the
  compiler's own tables: a compiled module carries code for its
  definitions. Nothing relies on that code (§6.6). Notation, macros,
  syntax, elaborators, `implemented_by`, `extern`, `export`, `csimp`,
  `initialize` and exported aliases all add to extensions that are not
  listed, and are refused for that reason. So is `local notation`: it leaves
  an entry. `@[simp]`, `@[grind]`, instances, `@[inline]` and `@[specialize]`
  are accepted. They change how a module that imports this one elaborates,
  and that module's term is still checked against a type fixed elsewhere.
- **Axioms.** Everything the module declares depends only on the project's
  whitelist (default `propext`, `Classical.choice`, `Quot.sound`). `sorry` is
  refused here. On Lean 4.36.0 each `native_decide` declares an axiom of its
  own, so it is refused as a declaration.
- **Imports**, by root. `Spec`, `Iface` and `Lib` are always allowed.
  `Contrib` is allowed only from a contribution: an interface or a library
  file cannot depend on one. Any other root must be in the project's
  `import_roots` (default `Init`, `Std`).

An interface file must also declare a constant with the module's own name
that is a definition or an inductive type, has no universe parameters and no
arguments, and is a type.

Two consequences were measured and are worth knowing before writing a
contribution. `deriving Ord` on a recursive type is refused, because Lean
generates a `partial` function for it. Every other derived instance tried
(`Repr`, `DecidableEq`, `BEq`, `Hashable`, `Inhabited`, and `Ord` on a type
that is not recursive) is accepted.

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
a PR that mixes library files with others or changes any existing file.

| kind | adds | accepted when |
|---|---|---|
| interface | `Iface/P<n>/<Name>.lean` | compiles, follows the file rules |
| fill / plan | `Contrib/P<n>.lean`, plus any new interfaces it requires | gate passes; type has the shape of §4.4 |
| refutation | `Contrib/P<n>.lean` of type `I → False` | gate passes |
| library | `Lib/P<n>/<Name>.lean` | gate passes |
| link, verification record | `Link/`, `verified/` | bot only |
| root or policy change | `Spec/`, `rave.toml`, build files, workflows | maintainer review |

### 5.1 Plans

A plan is verified as an implication, not as a good idea. Its sub-interfaces
need no review for soundness: a bad one is unmeetable or useless, and the plan
is still a true implication. So plans merge automatically. Two things limit
the damage of a bad one: plans are never exclusive, and a refutation of a
sub-interface kills every plan requiring it. A project may also require a
cheap screen before a plan merges (property tests of the new interfaces);
that is a setting: a check of the project's own that a merge waits for
(§6.9).

### 5.2 Refutations

A refutation is a closed proof of `I → False`. It is tied to its interface by
its type, so there is no question of whether the certificate is about this
spec. A vacuous interface (trivially met) is not a defect below the root: it
has a trivial fill, and the plan over it is still checked.

**A refutation passes back.** If `I → R` is merged and R is refuted, then I
is refuted: the two compose to `I → False`. A contribution `I → R` has the
shape of a plan for R that requires I, so nothing new is needed to submit
one, and R may be an interface the same pull request declares. Read from
I's side it is a *necessary condition*: something that must be possible if
I is. That gives a refuter the same move a solver has. Where an interface
is too large to refute in one piece, state a consequence of it that looks
false and prove that it follows; anyone can then refute the consequence
knowing only its file.

In general, I is refuted when `⊥` is established once I is taken as met
(the fixpoint of §3, started from I). So a step may need other interfaces
as well, as long as they are solved: with `I, X → R` merged, R refuted and
X solved, I is refuted; while X is open it is not. The status names the
contributions that lead from I to `⊥`. The composed term is not built or
checked as one. Each step is a contribution the gate checked, which is the
same trust as for a solved interface that no link was run on (§5.5).

The other direction does not hold, and that is where this differs from a
game tree. Refuting what an interface is solved *from* kills that plan and
says nothing of the interface: plans are ways found so far, not all the
ways, and the interface can be solved by another plan or directly.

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

`Lib/P<n>/<Name>.lean` holds what many components share: definitions and
lemmas in the namespace `Lib.P<n>.<Name>`, under the file rules of §4.5. A
library file is immutable once merged, like everything else; a correction is
a new file. A PR that adds library files adds nothing else.

Because library files are named by PR number and never change, a library PR
is as independent of other PRs as a contribution is. Nothing has to be
rebuilt when one merges.

An interface may import a library file. Whoever reviews the interface reads
that file too (§7).

### 5.5 Link

The link of a root is a file `Link/R<k>.lean` that the bot generates from the
contributions chosen for each interface (by default, the witnesses of §3):
one definition per interface in dependency order, each applying a
contribution's `term` to the definitions before it, and last a `term` of the
root's type. The term is applied with every argument given explicitly
(`@Contrib.P<n>.term`): the requirements of a contribution are read off its
type with no regard to how its binders are written, so a plan that
takes a requirement as an implicit or instance argument links like any
other.

`k` is one more than every revision main has ever held, read from main's
history. A number names one link for good: it is not used again after the
link it named was removed (§6.2).

The bot checks the link in four steps, and what each step reads matters.

1. **Build**, from nothing, not from its cached build of main. Every project
   module the link reaches through imports is probed and replayed there.
   This build runs contributed code, as every build of contributed source
   does, so nothing it wrote is relied on after this step except through
   the next one.
2. **Export.** The link's `term` and everything it depends on are written
   out as text, in the format of Lean's own exporter. The program that
   writes it reads files the build wrote, so it runs confined (read-only
   file system, no network) and its output is treated as untrusted text.
3. **Judge.** The strong tier judges that text (§6.2), in a tree that holds
   the specification and nothing contributed.
4. **Decide.** The core checks the probes: `term` has the root as its type
   and depends only on whitelisted axioms, and every module in reach keeps
   the file rules.

The judge's outcome is one of four, and the bot keeps them apart:

- **accepted**: the link is committed with its challenge and its
  verification records;
- **rejected**: the link is refused, whatever step 4 says;
- **unavailable**: the judge cannot run on this machine at all (it needs
  `bwrap`). The link is committed at level `compiled`, with no record;
- **error**: the judge was started and gave no verdict (stopped at the time
  limit, or ended in a way that is neither of its answers). Nothing is
  committed, and the ledger records the failure. A judge that broke is never
  read as a judge that is absent.

Between steps 2 and 3 the bot reads off the text which contributions it
covers: those whose `term` the link's `term` depends on, through any number
of steps. That is every contribution the link names, and also every one
whose term another is built on by importing it (§4.6). A contribution that
is imported and not used is not covered. The records of §6.2 are written
for exactly this set.

If the project names a program for the root, it is generated from the same
text, in the same tree as step 3 (§6.6):

    [[program]]
    root = "Spec.PayAll"
    module = "Spec.PayAllMain"
    run = "Spec.PayAllMain.run"

`run` has type `Root → List String → IO UInt32` and is the maintainers'. The
program's `main` is `run` applied to the link's `term`. The link's record
carries digests of the program, of the C it was compiled from and of the
text it was generated from. The program is put where the bot keeps programs
only after the link's commit is on main: a link that loses the race for
main, or is refused, leaves none. `rave program` builds it again from main
alone and compares; on the toy project all three digests come out the same.
The rebuilt program is kept apart and never replaces the one the link made.

## 6. The gate

### 6.1 Compile tier (every PR)

1. **Scope**, decided before anything of the PR is compiled, on the tree the
   merge would produce. Every changed path must be an added regular file
   (mode 100644) at `Iface/P<n>/<Name>.lean`, `Lib/P<n>/<Name>.lean` or
   `Contrib/P<n>.lean`, with `n` the PR's own number. Everything else is
   refused: a modified or deleted file, any other path (`Spec/`, `rave.toml`,
   the lakefile, the toolchain file, `Link/`, `verified/`, workflows), a
   symlink, an executable bit, another PR's number, library files mixed with
   others, a PR that does not merge cleanly.
2. **Build** the new modules in a copy of the bot's own build of main, in a
   sandbox (§6.3). The compiled files of modules already on main must come
   out byte for byte as they went in; a build that rewrote one is refused.
3. **Probe** the new modules (§4.5).
4. **Decide.** The file rules of §4.5. For a contribution, `requires` and
   `provides` from the type of `term` (§4.4). Single-interface refutations
   only, unless the project allows sets.
5. Interface tests, if the interface has any (§7). Not built yet.
6. **Merge** exactly what was checked: the merge commit is made from the tree
   that was built, and main is moved to it by compare-and-swap. If main moved
   in the meantime nothing is merged and the PR is checked again against the
   new main. A push to the PR's branch after the check changes nothing: the
   commit that was checked is the one merged.

Passing gives evidence level `compiled`.

### 6.2 Strong tier

An independent check that a constant has exactly the stated type and uses
only whitelisted axioms, by Lean's own judge for untrusted code: `lake
comparator`, which ships with the toolchain (checked on 4.36.0).

The bot writes a challenge file: the constant's name and type with `sorry`
for a body, importing the specification and nothing contributed. Comparator
builds the challenge inside a sandbox (`bwrap`, no network), exports it, and
compares it with the solution's export. It accepts only if the constant and
everything its type depends on are the same in the two, the solution uses no
axiom outside the list, and the kernel accepts the export. With `--paranoid` four more checkers bundled with
Lean must accept it too. The constant is named as a definition target
(`definition_names`), so it need not be a proposition: a root that is a
program with its proofs is judged as it stands.

The challenge imports the specification modules the link reaches, which the
bot reads off the built link, and no other. A project may therefore hold
roots whose specifications are independent and would not load together (two
versions of one language, each declaring the same names): each root is
judged against the specification it is built on, and the link's record lists
those modules (`spec`). The root is named, so its name has to mean one
statement: the bot builds and probes the specification modules the link does
not reach, in the trusted tree, and refuses the link (`root_ambiguous`) if
one of them declares the root's name too.

For a link the bot commits `Link/R<k>.lean`, the challenge `Link/C<k>.lean`
and the configuration `Link/R<k>.comparator.json`. Anyone with a checkout and
stock Lean can run the judge again:

    lake comparator --config Link/R1.comparator.json --paranoid

Run that way, Comparator builds the solution itself, beside the challenge.
The bot does not: it hands Comparator the text of §5.5 step 2
(`--solution-from-export`) in a tree where only the specification and the
challenge exist. A build of contributed code can rewrite the compiled files
of the specification next to it; in the bot's tree no such build has run.
Measured: with the specification altered in the build tree only, a judge run
there would see a consistent project, and the bot's judge rejects it.

Comparator checks terms. It says nothing about compiled code; the program
of a root is made from the text Comparator judged (§6.6). It says
nothing about the file rules of §4.5 other than axioms; the probe is still
needed for those. No other strong-tier tool is used: a separate kernel replay
adds nothing to the probe's own and Comparator's.

`gate.strong` in `rave.toml` says when it runs:

- `every-pr`: before each merge. Passing gives `verified` at once.
- `final`: once, on the linked root, when a root is first solved at level
  `compiled`. The check covers every term the link uses.

Either way the strong tier always runs on the final linked root, in a clean
checkout, before the project reports the root solved at level `verified`.
Built so far: the run on a link. `every-pr` is not built.

**Verification records.** The `verified` view cannot be read off the
contributions alone: under `final`, the tree just before a successful run
and the tree just after hold the same contributions. So each successful run
of the strong tier is recorded in the repository, as a file the bot commits
under `verified/`: `verified/R<k>.json` for a link, and `verified/P<n>.json`
for each contribution the link covers (§5.5). A record names:

- what was judged: the root, the revision, the contribution chosen for each
  interface, and the ids of all contributions covered; in the link's record
  also the program's digests, if the root has one;
- the commit it was run at;
- the gate configuration: tools and their versions, the toolchain, the axiom
  whitelist.

A contribution's record holds all of this itself, and does not depend on
the link's record being there. It needs to stand alone because an excision
(below) removes every link and every link's record, and the records of the
contributions that remain stay: what they say was judged was judged, and
the judged term never contained what the remaining contributions did not
import. The revision in a record names one link in main's history and no
later one, since numbers are not reused. Measured: with two roots verified
and one contribution excised, the other contributions' records are
unchanged byte for byte, each names exactly one commit in main's history
that added its link, and links made afterwards take new numbers.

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

- PR builds run with no network, none of the job's environment, and limits
  on time, memory, the size of a file and the number of processes, in a
  sandbox (`bwrap`).
- The workflow and gate code that run are those of main, never the PR's.
- Only the bot merges, after the gate passes on the PR rebased on main.
- `Spec/`, `rave.toml`, the build files and the workflows are protected by
  the scope rule (§6.1): a PR may only add files in three directories.

The local bot confines a build of contributed code when `bwrap` is
installed. The build is given a file system of its own that holds the
system's directories, the Lean installation, the dependencies and its own
tree, and nothing else of the machine: not the repository, the ledger, the
bot's kept builds, the gate's source or anyone's home directory. Only the
tree can be written. A write anywhere else either fails or goes to a
directory that ends with the build. The build has no network, its own
process table (so nothing it started is running once it has ended), and of
the bot's environment a fixed handful of variables (`PATH`, `HOME`, the
locale), so a token given to the bot's process is not given to the build.
The probe, the exporter and the generator (§6.6) run the same way, each
with what it has to read and its output directory. After a build the tree
is not asked where its dependencies are: the link to them is the build's
to change, and what runs next is given the place the bot knows. Without
`bwrap` nothing is confined, and a project with dependencies is refused
(below).

A build is also shown the same machine wherever it runs. Its tree is at
`/rave/tree`, the dependencies at `/rave/deps`, Lean at `/rave/elan`, its
home directory is empty, and its search path, locale, time zone and host
name are fixed; none of these is at the path it really has. So a file
cannot come to build on one machine and not on another because of a path
or a variable (§6.8). What a build can still tell of its machine is the
contents of the system's directories, the kernel's own files, and how
large and how fast it is. Lean is put at the fixed path when `elan`
installed it; otherwise its directories are shown where they are.

A confined command has no terminal and no shared memory of anyone else's,
and it is stopped when it goes past what one build may take. All its
processes together may hold three quarters of the machine's memory: the bot
adds up twice a second what they have written to, and ends the command as it
does at the time limit. Each process may write files of up to 4 GB, and
there may be 4096 processes and threads at once, or more on a machine with
many processors; `prlimit` sets these two inside the sandbox.
`RAVE_MAX_MEMORY_GB`, `RAVE_MAX_FILE_GB` and `RAVE_MAX_PROCESSES` change them
(a whole number, or `none`).

Memory is watched because the system's own limits for a process are on what
it asks for and not on what it uses. Lean asks for 1 GB for the stack of each
thread. Measured on four cores: a file that imports `Lean` and `Lake` has
7 threads and asks for 8.4 GB, of which it uses 0.1; held to 8 GB, it does
not start. A limit that Lean survives would limit nothing. What a process
only maps to read, such as Mathlib's compiled modules, is not counted.

These limits stop a build that takes all it can before it takes the machine.
They do not make the build safe or fair: memory can be taken faster than it
is looked at, files kept in the sandbox's `/tmp` are memory and are not
counted, many files may fill the disk, and what a build prints is kept
whole. The number of processes is not enforced for root. What bounds the
rest is the time limit and the machine, which on a hosted runner is thrown
away. `lake comparator`, which runs the strong tier in a sandbox of its own,
is under the time limit only.

The sandbox costs a fixed amount per build and nothing per file: the
compiler runs as it does outside, on the same files, bound and not
copied. Measured on four cores: starting it takes 5 ms; the toy project
builds in 0.45 s from nothing with it and without; the Mathlib project's
twelve modules build in 13.3 s with it and 13.0 s without, and a build
with nothing to do takes 6.2 s against 5.6 s.

This is what makes a hosted runner usable (§11): a job there holds a token
for the repository, and a build that could read the job's files and
environment could take it.

After a build, its tree is something contributed code wrote. The bot
treats it so:

- **It writes nothing into the tree.** The digests of a kept build are held
  in a directory of the bot's own, by commit, not beside the files.
- **It follows no link in it.** Compiled files are read without following
  links. A link, or anything else under the build directory that is not a
  plain file or a directory, is not opened, and its presence refuses the
  pull request (`build_tampered`), as does any change to a compiled file of
  main.
- **It keeps only compiled files.** What is kept of a build for later ones
  is the plain files under its build directory, copied out: no sources, no
  configuration, no links. A tree to build in always gets its sources from
  git, for the exact tree being gated, and from a kept build only those
  files, after their digests have been checked. So a build on kept files
  and a build from nothing start from the same sources. Measured: the two
  produce the same compiled files (all that Lean writes; the build tool's
  own notes differ, since they name the directory) and the same decision
  on the next pull request.
- **It reads it with the probe alone, run directly.** The probe is started
  as the gate's own executable with the search path given to it, never
  through the build tool of the tree it reads (which would evaluate that
  tree's build configuration), and it runs with the whole file system
  read-only. It must end well and answer exactly once, in order, for each
  module asked about, on its standard output. Anything else is a failure
  to observe, recorded as such (`gate_error`), and never an observation.
- **The exporter's output directory must hold its three files** as plain
  files and nothing else, since trusted steps write beside them next.

Measured: builds that plant links to a file outside the tree, under every
name the bot has written to and inside the build directory, leave that
file untouched; those inside the build directory are refused; a compiled
file of main replaced by a link to `/dev/zero` is refused without being
read.

Operations of bots that share a state directory take turns where they
would collide: appending to the ledger and handing out a pull request
number, keeping a build, and, for its whole length, a link or a program
rebuild (they use the one tree that holds no contributed code).

**Dependencies.** A project that requires other packages (Mathlib) has
their versions pinned in its manifest, which is a protected file. The
operator fetches and builds them once and tells the bot where they are
(`--deps`). They are trusted as the toolchain is. A tree with contributed
code in it gets them as a link to that directory, and since its builds are
confined to the tree, it can read them and cannot change them. The one tree
without contributed code (§5.5 step 3) has them as files of its own and
builds their object code there, once. Measured: a contributed build that
writes into a dependency fails, and the contribution is refused; one that
writes to the bot's ledger or to another path outside its tree changes
nothing there.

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

### 6.6 Compiled code

The kernel checks terms. What runs is compiled code. For a root that is a
program, the guarantee wanted is that the program computes the checked term.
A contributor is assumed to try to make the two differ, and Lean offers
several ways.

- **Attributes that name other code**: `implemented_by`, `extern`, `export`,
  `csimp`. Measured: a function `double n := n + n` marked
  `implemented_by` a function returning 666 is `42` at 21 to the kernel and
  `666` when run.
- **Functions whose term is a placeholder**: `partial`, `opaque`,
  initializers. The kernel sees a constant of the right type and nothing
  about what it runs.
- **Recursive copies.** For a recursive function `f`, Lean keeps a copy
  `f._unsafe_rec` whose body calls itself, and the compiler generates code
  from the copy, not from `f`. A file can declare such a constant by hand.
  Measured: with `def f (n : Nat) := n + 1` and a hand-written
  `f._unsafe_rec` returning 42, the kernel proves `f 0 = 1` and `#eval f 0`
  prints `42`.
- **Code that runs during the build.** Building a file can run code its
  author wrote, with the build's permissions. `#eval` is enough, and it
  needs no import. So everything a build writes is what the contributor
  wanted it to be: compiled modules, the code stored in them, generated C,
  object files. Measured twice: a later file's `#eval` rewrites the C file
  already generated for an earlier, honest file (`examples/lean/iotamper/`),
  and a file with Lean's API in reach replaces what the compiler stored for
  a definition from inside the elaborator (`examples/lean/TamperCompiled.lean`).
  In both, every compiled module is that of an honest file.

The gate refuses the first three at merge (§4.5; for the copies, below). No
check on a build's output can deal with the fourth. So the program of a root
is not taken from any build. It is generated again from the terms.

**How a program is made.** At link time (§5.5), from the text the judge was
given:

1. The generator starts in a tree that holds the specification and nothing
   contributed. Its environment is the toolchain, the project's
   dependencies and `Spec`, compiled there. No contributed file is read, and
   no contributed code has run in that tree.
2. It reads the text and adds every constant that is not already in its
   environment, in dependency order, each through the kernel. It refuses an
   axiom, anything `unsafe` or `partial`, and an opaque constant. A constant
   that is already in its environment must be the same in the text; a
   specification that was altered in the build is refused here.
3. An inductive type is added through the kernel. Its helper definitions
   (`casesOn`, `recOn`, `noConfusion`, `below`, `brecOn`, the constructor
   index) are derived by Lean's own functions, which also tell the compiler
   what they are, and each must equal what the text says.
4. The root's term must have the root as its type, be one of the constants
   just added, and depend only on whitelisted axioms.
5. Every new definition is compiled by Lean's compiler, from its term. `main`
   is added as `run` applied to the root's term and compiled. The result is
   written as C.
6. The C is compiled and linked with the toolchain's libraries and with the
   object files of the specification's modules, built in the same tree.

The text carries terms and nothing else. An attribute on a contributed
declaration is not in it, so the compiler never learns of it: the function
marked `implemented_by` above is compiled from its own body and prints `42`.
The text itself comes from an untrusted build, and that is acceptable
because every use of it goes through the kernel or through a comparison with
something Lean derived. Changing the text gives another term, which is
either refused or is itself a checked term of the root's type.

**Recursive functions.** The term of a recursive function is built from a
recursor or from well-founded recursion, and the compiler cannot generate
usable code from that. It needs the copy. The generator takes the copies
from the export, as a second file, and uses one only after the kernel has
accepted a theorem about it: with `B` the copy's body and every
`g._unsafe_rec` in it read as `g`, the statement `∀ xs, f xs = B xs`, proved
by the unfolding lemma Lean derived for `f`. The lemma is in the text and is
checked like any other theorem. So code generated from the copy returns
`f`'s value whenever it returns. It may fail to return where `f` is defined:
the check does not show termination. For Lean's own copies the recursion is
the one whose termination Lean proved when it accepted `f`.

In the test corpus all 18 honest copies pass (structural, well-founded,
mutual and local recursion, nested types, derived instances). A hand-written
copy for a function that is not recursive is refused: there is no unfolding
lemma to prove its equation.

The same check runs earlier, in the probe at merge, so that a forged copy is
refused when it is offered and not when someone links. To run it the probe
loads the module's extension data, and loading can run code the module's
author wrote (an initializer, a parser). It does so only when every
contributed module in sight adds entries to listed extensions alone, and
initializers are never listed.

**Case splits.** A `match` that names some constructors and has a default is
compiled through a helper definition that the compiler must be told about.
The export names each with its type and constructors; the generator builds
the helper again with Lean's own function and uses the hint only if the two
are equal.

**What the program is and is not.**

- A contributed `partial` function, initializer or opaque constant that the
  root's term reaches means no program. One it does not reach is not in the
  text and does not matter.
- `implemented_by`, `extern` and `csimp` on contributed code have no effect.
  The gate refuses them anyway (§4.5), so that an ordinary build of main
  behaves like the program.
- `@[inline]`, `@[specialize]` and instance attributes on contributed code
  are also absent. That changes speed, not results.
- A definition the compiler cannot compile (it uses a non-computable
  constant) is skipped and listed in the program's report. If `main` needs
  one, there is no program.
- Trusted, besides the kernel: the generator, Lean's compiler and runtime,
  the C compiler and linker, and the compiled code and attributes of the
  toolchain, the project's dependencies and `Spec`. A dependency is trusted
  as a whole, including its `implemented_by` and `extern` declarations.
- Not trusted: the build, the exporter, the text, the hints.

Measured (`tests/test_program.py`):

- A program with 197 added definitions, 112 of them compiled and 18
  recursive copies, covering structures, inductive types of several kinds,
  derived instances, the three kinds of recursion, `Except`, `StateM`,
  `ExceptT`, type classes, arrays, `Std.HashMap`, strings and numbers,
  prints the same 30 lines as an ordinary build of the same link.
- For the `PayAll` root the program is 14 definitions, 8 compiled. It runs
  and does what the specification says on both a paying and a failing input.
- `implemented_by` naming other code: the ordinary build prints the lie, the
  program the truth, and the judge accepts the terms. `extern` naming
  another C function has no effect on the program either.
- A later file that rewrites the C generated for an earlier one during the
  build: the ordinary program prints the wrong value, the generated one the
  right value.
- A forged recursive copy, a `partial` function, a false hint about a copy's
  lemma, a false hint about a case split, a truncated export: no program.
- An initializer the root does not reach: a program, without it.
- The specification altered in the build tree: no program, and the judge
  rejects.

### 6.7 The bot as a CI job

A project should not need a machine of its own. The bot therefore also runs
as a job of the project's repository on its hosting service, started by each
pull request (`action.yml`; a project's whole setup is the workflow file
`examples/github/rave.yml`).

A job has a clone, an empty directory for the bot's state, and the shared
repository as a remote. Three things differ from the local bot:

- **Main moves by a push.** The merge commit is pushed with the condition
  that main on the remote still is the commit the gate checked. If it is
  not, nothing moved; the job fetches main and gates again, as the local bot
  does after losing its compare-and-swap. So jobs for different pull
  requests run side by side with no lock between them. A push that fails
  for another reason (no access, no network) is an error and is not
  retried as a lost race.
- **The ledger is a branch** of the same repository (`rave-ledger`), holding
  the one file. A job reads it at its start and pushes its new entries at
  its end, with the same condition. If another job pushed first, its entries
  stay and this job's are put after them, renumbered and linked again. The
  branch shares no history with main, so no contributor's tree holds it,
  and it needs nothing set up. It is as safe from rewriting as the
  repository's other branches are; a project that wants more keeps it
  elsewhere (§12, item 5).
- **Pull request numbers are the service's.** The bot notes the account of
  a number the first time it gates it.

Kept builds of main are a cache the service stores between jobs. A job that
finds none builds main from nothing, and every kept build is checked against
its digests before use (§6.3), so the cache is for speed only.

The job holds a token that can push to the repository. It is given main's
workflow and main's files, never the pull request's; the pull request is
fetched as data and built in the sandbox of §6.3, which holds none of the
job's files or environment. That sandbox is the only thing between
contributed code and the token: whoever gets out of it can write to the
repository. The repository should therefore hold no other secret, and not
be trusted by anything that matters more. A pull request is gated as soon
as it is ready, whoever it is from: no first-time contributor waits for an
approval, and no account is held to a number of pull requests or of runs
(§12, item 4).

Measured, on a stand-in remote (`tests/test_remote.py`, and `action.yml`
itself run by `.github/workflows/ci.yml` on a hosted runner): two jobs that
share nothing but the remote merge two pull requests, the second from a
clone made before the first merge and with nothing kept; a refusal leaves
main where it was; a job overtaken between its check and its push says so
in the ledger, gates again and merges on the new main; its ledger entries
land after the other job's with the chain intact; a push to a remote that
is gone is an error.

Measured on real pull requests, in a private test repository holding the
toy project and the one workflow file: ten pull requests, opened singly and
up to five at a time. Accepted ones were merged by the job and show as
merged on the service; refused ones got a failed check; each got the
decision as a comment; a refused one was accepted after a second push. A
build that listed what it could see of the runner saw the toolchain, the
gate's executables and its own tree, and of the environment seven harmless
variables: not the job's checkout, where the token is, and no variable of
the job. A link started by hand was judged by `lake comparator` in the job
and committed with its record; an excision by hand removed a contribution.
A job takes about 50 seconds from nothing and about 40 with what the
service kept, of which the gate itself is under 5.

What the real service showed and the stand-in had not:

- Two jobs pushed the ledger at the same moment, and the service refused
  one in words the bot did not know. The job failed after its merge and its
  ledger entries were lost. Whether a failed push lost a race is now read
  off the remote's ref, not off the message.
- So a merge with no ledger entry does happen. A job now starts by noting
  the bot's commits on main that have no entry (`recovered`: the commit,
  its parents, its subject), once they are ten minutes old. It cannot say
  who the pull request was from.
- A pull request's job may read what the service keeps between jobs and
  may not write it. The workflow therefore has a daily run, and the by-hand
  runs, which write it.
- A contribution whose build depends on the machine. It was merged, and
  main then built on the runner and nowhere else (§6.8).

Pull requests from a fork, by an account with no rights on the project,
have run on a public example project: a fill was accepted and merged, and
a pull request that also changed the specification and the workflow was
refused (`not_added`), the step it added to the workflow never running,
since the job takes its workflow from main. One thing was found. GitHub
blocks `pull_request_target` in public repositories by default, so the
first run ended as "Startup failure" with no job; the owner allows the
workflow's events with an Actions policy (`rave init` says how). A project
is therefore not gated until its owner has done that once, and a run that
failed to start is not started again by itself: the pull request has to
get a new event (a push, or draft and ready again).

Not run: a branch rule that lets only the job
push to main, and a project with dependencies (§6.3), which must be
prepared in the job before the action runs. Known gap: the gate and the
push run in one job, where two jobs would keep the token off the machine
that built contributed code (`docs/two-job-gate.md` works that out).

### 6.8 A merged contribution that stops building

The gate accepts a file because it built once, on one machine, at one
moment. Everything after that builds it again: a job that kept nothing, a
maintainer's machine, a link checked on a build made from nothing. Building
a Lean file runs code the file brings (`#eval`, macros, elaborators), and
that code can look at where and when it runs. So a file can pass the gate
and fail later, by intent or by accident, and a merged file is never edited.

This does not touch what a link certifies: a link is probed again on a
build made from nothing and its term is judged from the exported text
(§6.2). What it touches is whether the project can go on.

**What the bot does.** A build of main is of everything that builds. A
contributed module that fails, or runs out of time, is left out, with
whatever imports it; the build is run again on the rest until a run adds
nothing. Only the project's own modules (`Spec`) must build. Then:

- `status` lists the pull requests with a file that does not build, apart
  from the contributions it counts. The gate and links work on the rest. A
  pull request that imports a broken file is refused, since its own build
  fails.
- The first time a pull request is seen broken, the ledger gets a `broken`
  entry: the account, the modules, the commit, which other broken pull
  requests its files import, and the end of the build log. On the hosting
  service the job posts this on that pull request, where its author sees
  it.
- `excise --broken` removes every such pull request; `excise --pr N`
  removes one. A broken pull request goes whole, with all its files:
  nothing can be read off a file that does not build, so nothing says which
  parts could stay. What imported it does not build either and is listed
  until it is removed the same way. The removal is posted on each removed
  pull request.
- A kept build remembers what it left out and does not try it again, so a
  file that never ends costs its time limit once per machine, not once per
  job. `status --again` tries again, for a failure that was the machine's.

Run on the real service (the test repository of §6.7): a pull request
whose file reads the clock and builds for eight minutes only was merged,
and so was one importing it. After the eight minutes a `status` run by
hand, which had to build both, succeeded, listed both as broken, and left
a comment on each pull request: on the first the build's own error, on the
second that it imports the first. `excise` with `broken` then removed both
in one commit and said so on each.

**How a submitter revises.** Before the merge, by pushing to the pull
request: every push is gated afresh, and a refusal says why (measured in
§6.7). After the merge, by a new pull request with the corrected file; the
old one is removed by a maintainer, or left broken, where it counts for
nothing. The bot tells the author on the old pull request in both cases.

**What can be caught at the merge.** A dependence on *where* the build
runs can be mostly removed by showing every build the same machine: the
tree, the toolchain and the dependencies bound at fixed paths, a fixed home
and search path, nothing else of the file system. Measured on the toy
project: built that way from two different directories, the build's code
saw the same paths and nothing of either directory, and the 24 compiled
files and build traces came out byte for byte the same
(`experiments/layout/same_layout.sh`). The sandbox of §6.3 now does
this. Before, it bound the tree where it was, and the directories above
it showed through: that is how the pull request of §6.7 told the hosted
runner from another machine. The same build step in a new pull request
of that repository is now refused there, as it is everywhere, and an
ordinary one beside it was merged.

That removes the accidents (an absolute path, a home directory, a search
path). It does not stop a file that wants to tell machines apart: the
build still sees the machine's system directories, which Lean needs, its
processor count and its speed. Closing that takes the system directories
from a fixed image as well, named by digest in the project's
configuration, and even then a build near the time limit passes on one
machine and not on another. That is not built, and is not planned: a file
that does get through is found and removed (above).

A dependence on *when* cannot be caught at the merge: the build that
passes today is the one that fails tomorrow. A second build under a
different clock would catch a file that reads the clock carelessly, not one
written to wait. The remedy with no gap is to run a contribution's build
once, at the gate, and keep the compiled module as the thing later builds
use, recorded by digest like the kept builds of §6.3 but stored for good
(§12, item 14). Until then such a file is found by the next build that has
nothing kept, and removed.

### 6.9 Holding a merge

The gate decides that a contribution is a true judgment, and what it
accepts is merged at once. That is the base layer and needs nobody. Some
projects want more before main moves. A root may be "a validator, with a
proof that it is sound": a validator that refuses everything is a one-line
solution, the gate accepts it, and the project then lists no open work.
Whether a validator accepts the programs it is for is a compiled run, in a
job of the project's own. So a project may say, in `rave.toml` on main:

    [merge]
    require_checks = ["accept-screen"]   # jobs of the project's workflows, by name
    hold_labels = ["review:hold"]

After the gate has accepted, and just before main moves, the bot reads
from the hosting service the check runs for the commit it gated and the
pull request's labels, and the core decides (`Rave.mergeNow`): the
contribution is merged if the newest run of every required check is over
and succeeded, and no hold label is set. Otherwise it is **held**: the
ledger records it (`held`, with the reasons), the pull request is told
once, and nothing moves.

- **A hold is no refusal and no answer.** The gate's entry stands as an
  acceptance; a later event for the same commit is not "answered already"
  by it (§6.7), because what the commit waits for is outside the ledger.
- **What is read is for the commit that was gated.** A push between a
  check's success and the merge is a different commit: it is gated, and
  its own checks are asked about. A project's workflow cannot give this by
  waiting in a job before the gate, since the gate reads the pull request
  again and gates its head as it is then.
- **Only check runs made by the hosting service's own job runner count**
  (GitHub Actions), by job name; the newest run of a name decides, so a
  job run again is judged by its last run. Runs of other checks are not
  read.
- **Who can lift a hold.** A check that passes, a label taken off, or a
  maintainer: a gate run by hand with `past-holds` merges what the gate
  accepts whatever holds it, and the ledger's `merged` entry says so.
  Running a workflow by hand takes write access to the repository, which
  is the authority wanted. A label that releases was considered and left
  out: a label does not say which commit it was set for, and a push right
  after it would be merged on its word.
- **When it is looked at again.** A hold lifts by something that is not a
  push, so the job runs again on a label set or taken off, when a workflow
  the project names has finished (`workflow_run`: the job finds the open
  pull requests whose head is the commit the check ran for), and by hand.
  Such a run does nothing for a commit that is merged or was refused, so
  a label on a refused pull request starts no second refusal. It does gate
  a commit that was never judged: the event that should have had it gated
  may have been lost.
- **Without a way to read, nothing is merged.** A bot that is not told how
  to read checks and labels (a local one) refuses to merge for a project
  with a `[merge]` section; if the service does not answer, the
  contribution is recorded as held and the job fails.

A check of this kind is run by the project's workflows on contributed
code, outside the gate's sandbox, and is the project's to make safe: on
GitHub a `pull_request` workflow has a read-only token and no secrets, and
runs the workflow file of the merge with main, which a contribution cannot
have changed and still be accepted. What a check proves about the
contribution is the project's affair; the gate's promise (§2) is neither
weakened nor extended by it.

Known window: a check that finishes in the second between the bot's
reading and its writing the hold to the ledger starts a run that may read
the ledger before the hold is there, and then does nothing. The pull
request stays held until the next event; a gate by hand ends it.

Run: the bot and the action's script on a stand-in for the service
(`tests/test_hold.py`, `tests/test_answered.py`), and the reader against
GitHub's answers for a real pull request. Not run: a hold from start to
finish in a hosted job.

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

The state of a project is one document, derived from main and from
nothing else (`rave blueprint`, `rave/blueprint.py`): the roots; every
interface with its declaration, the comment on it, and its state; every
contribution with its account, what it provides and requires, and whether
it is a fill, a plan or a refutation; the work list; the links. An
interface is in one of five states:

| state | meaning |
|---|---|
| verified | solved by contributions a verification record covers |
| solved | solved at the compile tier |
| open | not solved, not refuted, and needed: a root, or required by a live plan for something needed |
| refuted | a refutation of it, or of something that follows from it, is merged (§5.2) |
| not needed | none of the above: nothing that is needed requires it any more |

The bot writes the document after every change of main, as three files
on a branch of the repository that holds nothing else (`rave-state`):

- `state.json`, for programs. An agent that wants work reads `work`, and
  for each entry the interface's declaration and comment, the plans tried
  for it, and what requires it.
- `README.md`, which the hosting service shows as a page when the branch
  is opened: the work list with what each entry asks for, a diagram
  (interfaces as boxes, plans as circles), and tables. It needs nothing
  switched on.
- `index.html`, the same as one file with nothing to fetch: the diagram
  laid out in layers from the roots, a panel with the declaration of
  whatever is selected, and the tables. For a browser, or the service's
  page hosting.

A state is shown by a mark and a word as well as a colour. The same main
gives the same three files, so a job that finds them there writes nothing.
The branch shares no history with main and is only moved forward along
main: a job that read an older main does not put it back. Such a job's
clone may not hold the newer main at all (it started before the merge),
and "unknown commit" is then not taken for "not newer": main is fetched
and the question asked again. The gate's
comment on a pull request links to it. Run on the test repository of
§6.7: a pull request with a plan and the interface it needs was merged,
and the same job put the three files on the branch, with that interface
on the work list.

A sound plan with a needlessly strong requirement can sit unrefuted
indefinitely, and its requirements stay on the work list. The list is
ranked (§8.4), which keeps competing decompositions possible and puts such
a plan's requirements after those of a cheaper one. A plan that requires
what it provides puts nothing on the list. Review as a merge condition
comes after that, if at all.

### 8.2 Claims

Claims are advisory. A claim is an open pull request whose description or
title has a line `Claims: <interface>`; a draft is enough, and a draft may
be empty. It is the same pull request that gives the contribution its id
(§4.4), so claiming costs nothing extra: open the draft, read its number
`n`, push `Contrib/P<n>.lean`, mark it ready for review. A draft is not
gated. A claim never blocks: a valid contribution from anyone merges. A
claim that blocked would invite squatting, and with alternatives allowed
there is nothing for it to protect.

A claim lapses when nothing has happened on its pull request (a push, a
comment, an edit) for `claim_ttl_hours`, which a project sets under
`[coordination]` in `rave.toml`; the default is 72. Something happening
later makes it stand again. A pull request already on main claims nothing.

Built as part of the state (§8.1): the job lists the open pull requests,
and each interface in `state.json` carries its claims (pull request,
account, whether a draft, when last touched, whether lapsed). The page
shows them on the work list and marks an open interface with a standing
claim. The state is written again when a draft appears or moves, when a
pull request's description changes and when one is closed; a claim that
lapses with no such event is seen at the next run, at the latest the daily
one. Claims are read off text anyone can write: only a name that is an
interface on main counts, and nothing but the display uses them. The gate,
the status and the work list are the same with and without them. The
ledger gets `claim` once per pull request and interface, and
`claim_expired` each time it lapses.

Two jobs that list the pull requests at nearly the same time may write the
state in either order, so the older list can be the one that stays until
the next run.

Run on the test repository of §6.7. A draft pull request with the claiming
line was not gated; its job wrote the state, with the claim on the work
list, in under a minute, and the ledger got the entry. The file was then
written, checked in the clone and pushed with `send` (§8.3); marked ready,
the pull request was gated and merged, and the state no longer listed the
claim. A second claim was opened by the `claim` command itself and went
the same way. Marking ready from the command was not exercised there: the
access that run had did not allow it, and the pull requests were marked
ready by other means. One run was seen cancelled: a push and the marking
ready arrived in the same second and shared a concurrency group, in which
a newer run takes the place of one still waiting. Had the one waiting been
the gate's, the pull request would not have been gated. The runs that only
write the state are now a group of their own.

**An event is a snapshot, and the gate does not decide from it.** On the
first project of some size, a fill was pushed and marked ready five
seconds later, which is the order `send` produces. The run for the push
had been told "a draft" and did not gate; the run for the marking ready
had been told the commit before the push, found the pull request moved
on, and left the decision to the run for the newer commit. Nothing
decided. So the gate's job now asks the service what the pull request is
when the job runs: closed or a draft, it is not gated; ready, its head as
it is then is gated, whichever commit the event named. Two jobs can then
end up at the same commit (a push while an earlier job was starting). Jobs
of one pull request run one at a time, and the second finds its answer in
the ledger: the commit is merged, or it was judged on the same main after
the second job's event, so nothing that judgement read has changed. It
does nothing and says so. An event later than the judgement (marked ready
again), a moved main, and a job run again by hand all gate again.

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
- **The contributor's commands.** Four commands, run in a clone of the
  project, cover the path from the work list to the gate:
  - `work` prints what is open: each interface's comment, where it is
    declared, the plans tried, who has claimed it. It reads the published
    state if that is of the remote's main, and otherwise works the state out
    in the clone. Either way it lists the project's pull requests itself
    and works out again what depends on them (claims, what was tried, the
    order, the list for refuters): the page is only as fresh as the last
    job that wrote it, and for a minute or two a new claim is on a pull
    request and not on the page. That gives what the project's job would
    write now (tested by comparing the two whole). If it cannot list them
    it says so, with the reason and the time the page's claims are of: a
    list without claims looks like a list on which everything is free.
  - `claim <interface>` pushes a branch with nothing new on it, opens a
    draft pull request with the claiming line, and writes the file to start
    from, `Contrib/P<n>.lean`, with the import and the type in place. With
    `--needs A B` it starts a plan: an interface file for each name and a
    `term` that takes them as arguments. It reads the claims as `work`
    does, and once its own claim is open it looks once more: two who looked
    at the same moment both saw the interface free, and each is told of
    the other then. A claim still blocks nobody. When someone else's
    contribution then solves or refutes the interface, the claim that is
    left is marked in the state (nothing left to fill), `work` says so to
    its owner, and the project's job says it once on the pull request
    (ledger: `claim_settled`). It is not closed: a second solution is
    still a contribution.
  - `check` runs the gate in the clone on the contribution's files added to
    the remote's main, and prints the decision the project's gate would
    give. Nothing is sent. When the build fails it prints the first errors
    with their places before the end of the log (which alone is often the
    middle of a goal), and where the whole log is kept. The gate's comment
    on a pull request has the first errors too.
  - `send` checks, pushes the files to the pull request's branch and marks
    it ready for review, which is when the project's gate looks at it. If
    it cannot mark it ready it prints what `gh` said, and that the gate has
    not been asked yet.

  None of this is trusted by the project, and the gate decides as for any
  pull request. The clone's branches, index and checked-out files are not
  touched, except that `claim` writes the starting files where there are
  none: commits are made without a checkout, the remote's main is kept in
  a ref of the tool's own, and builds are under `.git/rave`. A worker's
  loop (§8.5) is these four commands around whatever writes the term.
- **From hole-style files** (to build): take a file whose holes are
  declarations with `sorry` or `by vibe` as their body, as `vibe`'s plan
  mode leaves it, and turn each into an interface file and an argument of
  `term` (naming spec hypotheses for `vcgen`). A helper that uses a hole
  has to be given the hole as an argument, which the text of a hole-style
  file does not do, so this is more than a change of one line per hole.

### 8.4 Ranking, guidance and a pool of workers

The ranking is built, in the core (`RaveCore/Rank.lean`); the worker's
loop and the maintainer's orchestrator are not.

The project is an and-or graph: an interface is solved by any one fill or
plan for it, and a plan needs all it requires. That is the structure
proof-number search works on, and the ranking is its numbers.

**Numbers.** Each interface has a number, an estimate of the work left to
solve it, counted in interfaces still to be solved directly. A solved
interface has 0 and a refuted one has none. An open interface with no live
plan is a leaf: 1, or the maintainers' estimate for it. An open interface
with live plans has the least, over those plans, of the sum of the numbers
of what the plan requires; solving it directly is not priced, unless the
maintainers give an estimate for it, which then competes with the plans.
So where someone has published a plan, the work is the plan's leaves, as
in the search: an expanded node is worked on through its children.

**Order.** An entry of the work list is an open interface to solve
directly. Its score is the least total work to some root over the ways
that solve this interface directly: its own direct work, plus the rest of
each plan on the way up, the cheaper way at each choice. The list is
ordered by score, so the entries that bring some root closest come first,
and an entry on a dearer alternative plan comes after those on the cheaper
one. Entries whose direct work is not priced (an interface with a plan
that leads somewhere) come last: they are ranked through their plans.
Equal scores keep the order of the unranked list.

**Parallel workers.** Each standing claim on an interface (§8.2) adds a
penalty to its direct work, by default 1 (`claim_penalty` under
`[coordination]`). This is the virtual number of parallel proof-number
search: the way through a claimed interface looks dearer to the next
worker, who is led to another plan or another root when one is within the
penalty. Among the requirements of one plan the scores are equal, since
all of them have to be solved, and the unclaimed come first. A claim is a
price and not a lock: when everything else is dearer by more than the
penalty, a second worker joins. When the claim lapses, or its pull
request is merged or closed, the number falls back.

**Circles.** Plans can wait for each other. Two rules keep that from
distorting the list, since a plan is accepted on its type alone and anyone
can publish one:

- A plan that requires what it provides is no plan, for the work list and
  for the ranking: it can only be applied once its interface is solved
  some other way. What else it requires is not put on the work list, and
  no number changes.
- Plans in a longer circle (X from Y, Y from X) leave the interfaces on it
  without a number through any plan. Those on a circle that leads nowhere
  else are taken for leaves, and this is repeated until every open
  interface has a number. An interface that only waits for such a circle
  is still ranked through its plan.

A plan that is sound but asks for far more than needed still raises its
interface's number, as a real plan with many requirements would. The
remedy is the maintainers': an estimate on the interface, which prices
solving it directly, or a refutation of what the plan requires.

**Estimates.** A table `[estimates]` in `rave.toml` gives, per interface,
the work to solve it directly, in the same unit (a positive whole number).
`rave.toml` is on main and only maintainers change it. Estimates and
claims move the ranking and nothing else: the gate, the status and links
do not read them, and the ranked list is always the work list in another
order.

**In the state.** `work` in `state.json` is in ranked order; each
interface has `number`, and on the work list `rank`, `direct`, `score` and
`via` (the plan its number comes through). The page lists the work in
that order with each score.

Checked on generated projects (§13.3): the ranked list is the work list
reordered and is in order; a solved interface has 0, an open unrefuted one
a finite positive number, and each number is the least of its direct work
and its live plans at those numbers; an entry with priced direct work has
a score; claims only raise numbers; a plan that requires what it provides
changes neither the work list nor any number. The cases above are also
tests one can read (`tests/test_rank.py`).

What the numbers are not. The unit is "one interface solved directly",
the same for a one-line lemma and a hard theorem unless a maintainer says
otherwise. A sum over a plan's requirements counts a requirement shared by
two branches twice.

**Doubt: the second number.** The graph is an AND/OR graph, and proof
number search keeps two numbers per node. The second, the disproof number,
is here the least work to refute an interface. Its two rules fare
differently. At a plan the rule holds: one refuted requirement kills the
plan. At an interface it does not: refuting every plan for it refutes
nothing (§5.2), so the number cannot be summed over the plans. What does
carry a refutation to an interface is something that follows from it, and
those steps are in the graph. So the number is defined along them, and
called the *doubt number* because it is a guess: it speaks only of the
ways found so far. Small means doubtful.

- A refuted interface has 0, a solved one has none.
- Otherwise it is the least of refuting the interface directly and, for
  each merged contribution that needs it for some other interface R, of
  refuting R and solving the rest of what that contribution needs (the
  doubt number of R plus the proof numbers of the rest). That is
  `refuted_back` of §13.3 read as a cost. It makes doubt pass down a plan:
  if R is doubtful, so is what R was to be solved from.
- Refuting directly is priced from what is recorded. With nothing known it
  is 3. Each contributor who looked for a refutation and found none adds
  one; each claim that came to nothing takes one off; it is at least 1. A
  table `[doubts]` in `rave.toml` replaces the figure for an interface,
  as `[estimates]` does for the work to solve one.

It is used in two places, and moves no proof number, no score and nothing
the gate or the status reads.

*The list for refuters* (`doubtful` in the state): the work list with the
most doubtful first, and among equals first the entry whose refutation
would spare the most work, counted as what the live plans that need it
still need beside it. Each entry names where to look: the interface
itself, or, where its number comes through steps, the interface at the
end of them whose direct refutation the number counts on. That one may be
on no work list, since nothing needs it solved. A worker on the task of
refuting takes this list (§8.5).

*A tie in the work list*: among entries with the same score and the same
number of claims, the less doubtful comes first. Search on a game tree
goes to the most doubtful child of an AND node first, because one test
there settles the child either way. Here a solver cannot settle a false
interface, it can only fail on it. So the doubtful one goes first on the
refuters' list, and solvers start where their work is least likely to be
for nothing.

A look that found nothing is recorded where everything else is: the pull
request. A worker that gives up on refuting adds the line `Not refuted:
<interface>` to its pull request's description before closing it, and the
project's job reads that line off the open pull requests and the hundred
closed last, and puts `looked` in the ledger once per pull request and
interface. Looks are counted by account, so one contributor looking twice
counts once. Like a claim it is text anyone can write, and a quick look
counts as much as a thorough one; what it can do is move an interface
down the refuters' list and up among equals on the work list. A
maintainer who knows better writes the figure in `[doubts]`.

Checked on generated projects (§13.3) and in cases one can read
(`tests/test_rank.py`).

**Both ways of working then read one list.** A person or agent choosing
for itself reads the ranked work list in the state document. A donated
worker takes its first entry (§8.5).

### 8.5 A worker, and a maintainer's loop

**A worker** is the four commands of §8.3 in a loop around an agent
(`rave worker`, `rave/worker.py`). It runs where the donor runs it, with
the donor's agent and keys; nothing of a donor's is handed to the
maintainer, and the project trusts nothing a worker says: its gate decides
as for any pull request.

    python3 -m rave worker -C CLONE --agent 'my-agent {task}' --max 5

One turn of the loop: read the state; take the first entry of the ranked
list that this clone holds no claim on (entries ranked through a plan of
theirs are left to that plan's requirements); claim it, which opens the
draft pull request and writes the file to start from; write the task as a
file and run the agent on it; run the gate here on what the agent wrote;
on a refusal run the agent again, told what the gate said, up to
`--rounds` times; then send it, or give the claim up by closing the pull
request. The files of an attempt given up stay in the clone.

The agent is any shell command, run in the clone. It gets the task as a
file (`{task}` in the command, `$RAVE_TASK`) and the names in
`$RAVE_INTERFACE`, `$RAVE_PR`, `$RAVE_FILE`, `$RAVE_CHECK`. The task
(`rave/prompts/`) says what a solution is, quotes the interface's file,
names the one file to write and the command that checks it. The quoted
file was written by another contributor, so the task marks it as data;
that is a request to the agent and no protection. The protection is the
donor's: give the agent no more access than the clone and the check.

Parallel workers need nothing more. Each reads the same list; each claim
raises its interface's number (§8.4), so the next worker's first entry is
another one. Two workers that start in the same minute can take the same
entry; one of the two contributions is then a second solution, which the
gate accepts and the status does not need.

**Tasks.** `--task fill` (the default) asks for a term of the interface.
`--task plan` asks for a split into smaller interfaces the agent
declares, and `--task refute` for a term of `<interface> → False`, or
for something that follows from the interface and can be refuted more
easily (§5.2). Given more than once, the next task is tried under the
same claim when the one before came to nothing. A worker whose task is
to refute takes the list for refuters instead of the work list (§8.4),
and when it finds nothing says so on its pull request, which raises the
interface's doubt number.

**What needs a second look.** The state says, per interface, what was
tried before (`tried`): the pull requests that claimed it and are neither
on main nor a standing claim now (closed, lapsed, or moved to another
interface), and how often the gate refused a pull request that claimed
it. Both are read off the ledger, so they are known only where the bot's
ledger and the open pull requests are: in the project's own job. An open
interface with `attention_after` or more dropped claims (3, or
`[coordination] attention_after` in `rave.toml`) is on the list
`attention`, and marked on the page. It is information for whoever picks
work. It moves no rank: a worker that failed says little about the next
one, and an interface nobody can fill should be planned, not avoided.

**A maintainer's loop** is then the same worker pointed at that list:

    python3 -m rave worker -C CLONE --attention --task plan --task refute --agent ... --wait 600

For each interface that workers gave up on, an agent of the maintainer's
writes a plan, whose smaller interfaces go on the work list for the pool;
or, if it finds none, tries to refute the interface. A plan or refutation
from this loop is a contribution like any other: it goes through the
gate, by pull request, under the maintainer's account. The maintainer's
other levers are data on main: `[estimates]`, and the roots themselves.

There is no dispatcher that assigns work to workers, and no channel
between the loop and the pool other than the repository: the ranked list
and the claims are the assignment. What this gives up is central
judgement of which worker suits which interface; what it keeps is that a
donor's worker needs no account with the maintainer and no trust from
them.

Run for real once, on the test repository of §6.7: one worker with a
headless coding agent as its command, allowed to edit files in the clone
and to run the check and nothing else. It took the one open root (the
maximum of a non-empty list, with its property), opened the draft pull
request, and the agent's first file was accepted by the gate in the clone;
the worker pushed it, and the project's job accepted and merged it. One
step was done by hand: marking the pull request ready, which the `gh`
command could not do from the sandbox this ran in. Not run: several
workers at once, a second round after a refusal with a real agent, and
the maintainer's loop on a real list (the tests script all three).

### 8.6 The base layer, and steering

Coordination has two layers, and the first has to work alone.

**The base layer needs no agent and no model on the maintainers' side.**
The state, the claims, both numbers, the work list, the list for refuters
and the list for a second look are functions of three things: main, the
ledger, and the pull requests. The core computes them, the same way every
time, in the project's job on each event. A project whose maintainers
write the roots and then do nothing still has a ranked list that workers
spread over, refuters sent to where claims were dropped, and a refutation
that takes the plans built on it off the list.

**Steering is optional and goes on top**, through two channels that are
ordinary data. Neither can change what is solved, refuted or open; it
changes the order in which things are tried.

| | base, computed | steering |
|---|---|---|
| order of the work | proof numbers; a claim as a penalty | `[estimates]` |
| where refuters look | doubt numbers from dropped claims and looks | `[doubts]` |
| what needs a second look | dropped claims against a threshold | `attention_after`; the maintainer's loop (§8.5) |
| how work is split | the plans contributors send | plans from the maintainer's loop |
| how long a claim stands, what it costs | 72 hours, 1 | `claim_ttl_hours`, `claim_penalty` |
| when an accepted contribution is merged | at once | `[merge]`: checks to wait for, labels that hold (§6.9) |

The first channel is the tables in `rave.toml`, on main, changed by
whoever may push to main. A maintainer can write them by hand, or run an
agent that reads the state and the interfaces and proposes figures: the
tables are the whole interface such an agent needs, and none is built.
The second channel is contributions (plans, refutations, things that
follow from an interface), which a maintainer's agent sends through the
gate like anyone's.

The rule for what goes where: anything a project cannot do without is in
the base layer and is computed; anything that takes judgement is a figure
or a contribution someone may supply, with a computed default when nobody
does.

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
the commit, and the digest of the record before it, so that a removed or
altered record shows. By kind:

| record | extra fields |
|---|---|
| `interface_added` | name, file hash |
| `contribution_merged` | provides, requires, imports, file hash, gate result (tier, tool versions, toolchain) |
| `contribution_rejected` | reason class (scope, banned token, compile, type shape, axioms, tests, timeout, strong check), file hash |
| `pr_opened` | file hashes at open |
| `claim`, `claim_expired` | the pull request and its account, the interface, when the pull request was last touched |
| `looked` | the pull request and its account, the interface it says it looked for a refutation of and found none (§8.4) |
| `verified` | the terms covered, tool versions |
| `excised` | what was asked for, every pull request removed and its account, the paths, the reason |
| `broken` | a merged pull request first seen not to build: its modules, the commit, the broken pull requests it imports, the end of the build log (§6.8) |
| `recovered` | a commit of the bot's on main that no entry names (§6.7) |
| `link` | the chosen term per interface, the selection policy, the contributions covered, the judge's outcome (a judge that gave no verdict is an entry too) |
| `held` | a commit the gate accepted and the project's `[merge]` section holds: the checks and labels that hold it (§6.9). A `merged` entry made past a hold by a maintainer says `past_holds` |
| `gate_error` | a pull request the gate could not observe (the probe failed or gave no full answer), and why |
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

Compiled on Lean v4.36.0 (`examples/lean/check.sh`, 13 checks): the three rows
of the table in §4.2; the `vcgen` example ported from `vibe` in bundle form,
its plan and link on the standard three axioms and its two runs; one level of
`@[specialize]`; the name clash between two bare contributions and its
absence under the namespace rule (`examples/lean/clash/`); a copy of a
function defined by well-founded recursion, derived from its checked term,
compiled and run (§12, item 6).

Build-order steps 1 and 2 (§14), on Lean v4.36.0, a toy project with four
roots (`tests/`, 83 tests, about twenty minutes; two more are skipped unless
asked for):

- The core's checks (§13.3) on 3,000 generated projects and 6,000 generated
  PRs, with no failure, and with a count of how often each property's
  antecedent was met. Two controls: selecting the first merged provider of
  each interface, in place of its witness, fails to link a solved interface
  over a thousand times in those projects, and a second PR under an already
  merged number is refused. The generated PRs include modules with honest
  compiler copies (2,910 accepted modules had one), six forgeries of a
  copy, opaque and quotient declarations, a private name of another
  module, a file that is not a module, and two probe answers for one
  module; all of the latter are refused. Two more controls, run by hand: a
  gate that takes any name ending in `._unsafe_rec` for a copy, and a gate
  that reads the first of two answers, each fail the checks.
- A project's life, through the real build: a plan with its interface, an
  identity plan merged before any fill, a fill, a library file, a fill that
  imports it, a second fill that imports the first, the benign corpus; status
  after each; the link of the `PayAll` root, which skips the identity plan,
  and its two runs; an excision that takes the importing fill and the link
  with it; a new fill and a new link. Manifests recorded in the ledger equal
  those read back from main alone.
- A refuted interface and the plan it kills. Then an interface the refuted
  one follows from, with real Lean files through the gate: open work while
  nothing relates the two, refuted once the step between them is merged,
  with the plan that needs it dead and the two contributions named.
- 24 PRs refused on scope before any build, and 42 refused on what the
  compiled file holds, each with the expected refusal: `sorry`, an axiom,
  `native_decide`, `partial`, `unsafe`, hand-written compiler copies,
  `implemented_by`, `extern`, `export`, `csimp`, `initialize`, notation,
  macros, names outside the namespace, a theorem forged with the kernel
  switched off, a build that overwrites a compiled spec file, a file that
  is not a module, wrong type shapes, and wrong interface files among them.
- Main moving between check and merge (checked again, then merged), a push
  after the check (not merged), a PR from an old main.

- The strong tier on a root that is a program. `lake comparator` accepts the
  linked `PayAll` root as a definition target, also under `--paranoid`
  (Lean's kernel, `lean4lean`, `nanoda`, `con-leche`, `con-ron`), and
  rejects a root built on `sorry`, on an added axiom, or of another type.
  After the link, the root and the two contributions it uses are solved at
  level `verified` and the rest are not; the judge run again on a plain
  export of main accepts; the link's text is reproduced from the ledger's
  record of it; an excision removes the records it must.
- Programs generated from the checked terms, and the attempts to make one
  differ from its term (§6.6, which lists them).
- A link's program built again from main alone: the text, the C and the
  executable have the recorded digests.
- The judge run in a tree without contributed code, on the exported text
  (§6.2).
- Three ways to make compiled code differ from the checked definition, on
  plain Lean files outside the gate (`examples/lean/UnsafeTwin.lean`,
  `TamperCompiled.lean`, `iotamper/`). These are what §6.6 answers.
- A project that depends on Mathlib (`experiments/mathlib/`), first with
  the exporter and the generator driven by hand: four linked roots, among
  them code that calls Mathlib's functions, a proof by `simp` and `ring`,
  and a module that imports all of Mathlib and computes with a range of its
  types. For each the judge accepts the export (11 to 36 MB, 14 to 34 s
  under `--paranoid`), and the program is generated, linked with Mathlib's
  code and runs: the last prints the same 18 lines as an ordinary build. A
  program is 139 to 171 MB and takes one and a half to three minutes the
  first time, when the C of every Mathlib module in scope is compiled, and
  5 to 15 s after.
- The same project through the bot (`tests/test_mathlib.py`, run on
  request: it needs Mathlib fetched), with the dependencies read-only to
  contributed builds (§6.3): three roots gated, linked, judged and given
  programs; a build that writes into Mathlib refused; a link's program
  built again from main with the same digests. One of the roots uses a
  library file that, with `import Mathlib` alone, replaces the code the
  compiler stored for its own function. The gate accepts the file; an
  ordinary build of main prints 42; the program prints 1. About 14 minutes.
- Builds confined to their tree, on the toy project with a stand-in for
  dependencies (`tests/test_deps.py`).
- What a build can see (`tests/test_isolation.py`, §6.3): a build step that
  looks for a file elsewhere on the machine, the ledger, the repository,
  the kept builds, the gate's source, and a variable set in the bot's
  environment finds none of them, with a control that a failing step does
  fail the build; a tree whose link to the dependencies was pointed
  elsewhere, with nothing of that place given to what runs next. A build
  step finds its tree, its home, the search path, the host name and the
  time zone as fixed, and nothing at the paths its tree, the bot's
  directory and Lean really have; a step that needs a directory above the
  tree's real place, as the test pull request of §6.7 did, fails. The
  Mathlib project of §6.3 builds and links with its dependencies at the
  fixed path.
- The bot as jobs that share only a remote repository
  (`tests/test_remote.py`, §6.7), and as jobs of a real repository on ten
  real pull requests (§6.7).
- A hosted runner (`.github/workflows/ci.yml`): on GitHub's stock Ubuntu
  runner (2 cores, 7 GB) `bwrap` works as the runner comes, with no
  setup; rave builds in 47 s including the toolchain download, and this
  whole list except the Mathlib project runs in about ten minutes.
- What a build leaves behind (`tests/test_isolation.py`, §6.3): links
  planted to a file outside the tree, under every name the bot has written
  to after a build and inside the build directory, with that file
  unchanged; a compiled file of main replaced by a link to `/dev/zero`, a
  link in place of a new compiled file or directory, and a named pipe,
  each refused; a kept build that was altered, rebuilt; a build on kept
  files against a build from nothing; seven stand-ins for the probe that
  answer twice, for another module, for too few, with a failing exit, on
  the wrong stream, with other output, or never, each refused as no
  observation; a tree whose build configuration would leave a mark if the
  build tool read it, probed without the mark; an exporter that leaves a
  link beside its output.
- Records (`tests/test_records.py`, §5.5 and §6.2): a link through a fill
  that imports another covers both, and an import that is not used covers
  nothing; two roots verified, one contribution excised, the surviving
  records unchanged and each naming one link in history, new links
  numbered past all old ones; a judge that gives no verdict, with nothing
  committed and a ledger entry; a link that loses the race for main, with
  no program left; a rebuilt program beside the recorded one, which is
  unchanged; plans that take their requirement as an implicit, a strict
  implicit, an instance and three mixed arguments, each linked and judged;
  48 pull request numbers handed out by eight bots at once, all distinct.
- A merged file that stops building (`tests/test_broken.py`, §6.8): a
  contribution whose build goes through only where the search path has a
  certain entry (the test changes what the sandbox gives, standing for what
  a build can still see of its machine), merged with one that imports it
  and one that does not, then the entry and every kept build taken away. Status lists the two as broken and counts
  the third; the ledger names both accounts once; a new pull request is
  merged and one importing the broken file refused; a root is linked;
  `excise` removes both, or one and then the other; main then builds from
  nothing. A build that never ends is cut off and listed the same way. A
  failure put right is taken back with `status --again`. A project whose
  own specification does not build is an error. The comments for the
  authors are produced from the ledger entries.
- The state document (`tests/test_blueprint.py`, §8.1): on a project with
  a plan and its fill, a refuted interface with the plan it killed, and a
  plan whose requirement is open, the five states, the work list, who
  provides and requires what, each declaration with its comment, and a
  root found in a file its name does not suggest; the three files, with
  the page's embedded data equal to `state.json`; the branch created,
  left alone when nothing changed, moved on after a merge (which turns an
  interface from open to not needed), and not put back by an older state;
  the command run as a job against a remote. Claims (§8.2): read from a
  description or a title, several in one pull request, a quoted or listed
  line; a name that is no interface, a line with more after the name, a
  pull request already on main and one with no readable date claim
  nothing; lapsed by the project's own number of hours; the state the
  same but for the claims; the ledger entries written once, and only by
  the run that publishes. The page was looked at in a browser, light and
  dark; no test opens it.
- The ranking (`tests/test_rank.py`, §8.4), on projects small enough to
  read: the nearest root first; a claim sending the next worker to another
  requirement, and to another root only when the penalty outweighs the
  difference; the cheaper of two plans; estimates; plans in a circle, an
  interface that waits for a circle, and a plan that requires what it
  provides; a refuted requirement and a solved one. Its properties are in
  the core's self-check.
- The contributor's commands (`tests/test_contribute.py`, §8.3), in a
  clone whose remote is the test project and with a stand-in for the
  hosting service's command: the work list, computed in the clone and
  read from the published state; a claim (the branch, the request for a
  draft pull request, the starting file); the starting file refused and
  not sent; the finished one accepted in the clone, pushed as the
  contributor's commit and marked ready, then accepted and merged by the
  project's bot; a plan's starting files; existing files not overwritten;
  the clone's branches, HEAD and index unchanged; and what is refused
  outright. Against a real hosting service: §6.7.
- The doubt number (§8.4), in cases one can read (`tests/test_rank.py`):
  nothing recorded; dropped claims and a look that found nothing, and the
  two lists they reorder; a maintainer's figure; doubt passing down a
  plan and along what follows from an interface, with where to look; a
  refutation that needs something solved. In the published state
  (`tests/test_blueprint.py`): looks read off open and closed pull
  requests, one contributor counted once, a closed pull request claiming
  nothing, the ledger entries, `[doubts]`, and that none of it changes
  what is open or how much work is left.
- A worker's loop (`tests/test_worker.py`, §8.5), with a script for an
  agent and the same stand-in for the hosting service: the first three
  entries of the list taken in its order; a plan sent where the agent
  wrote one, with the interface it declares, and that interface taken on
  the next run; a second round told what the gate said of the first, and
  accepted; a claim given up and its pull request closed where the agent
  wrote nothing; a refutation's starting file; two tasks under one claim;
  everything sent then accepted and merged by the project's bot. What
  was tried before and the list for a second look are in
  `tests/test_blueprint.py`: a claim that stands, one that lapsed, pull
  requests closed, a refusal at the gate, the threshold from `rave.toml`.
- An earlier experiment with Lean's separate code generator
  (`experiments/codegen/`), which the generator of §6.6 replaced.

Not tested: pull requests on a real hosting service (the bot's hub is a
local repository; only rave's own tests have run on a hosted runner); a
sandbox for the gate's own build
(Comparator brings its own); the strong tier per PR; interface tests;
nested plans (a plan applied to a plan) for specialization; frame conditions
across an abstract callee; exception-heavy monad stacks in bundle form;
a program of realistic size (the largest generated has 197 definitions) and
a proof that reaches far into Mathlib (the largest export has 8,100
declarations);
how fast generated programs are without the contributed inlining and
specialization attributes. The alarm is exercised only on generated data: producing it
for real needs an inconsistency.

## 12. Open questions

Each has a proposed default for version 1.

1. Link selection when several solved paths exist. Default: the witnesses
   (§3); a project may choose fastest on the interface's tests, subject to
   the acyclicity check.
2. Whether plans need a screen before merging. Default: none (a project
   that wants one names its check under `[merge]`, §6.9); rely on
   refutations and the audit trail, and rank the work list first (§8.1).
3. Refutations of a set (`I₁ → I₂ → False`). Default: single-interface
   refutations only.
4. Abuse limits. Version 1 has none but the limits of one build (§6.3) and
   the time a job may take: any account's pull request is built when it is
   opened and at each push. To be decided: that a first-time account's PR
   needs a maintainer's approval before CI runs, and a cap on open PRs per
   account.
5. Where the bot's storage for the ledger is (§9). As a CI job the bot
   keeps it on a branch of the project's repository (§6.7), which needs no
   setup and is no better protected than the repository. A separate
   repository with its own credentials is the alternative.
6. Termination of generated programs. The check on a recursive copy shows
   that the program returns the right value when it returns (§6.6). A
   forged copy that satisfies its equation and loops is not excluded.
   Lean's own termination proof does not cover this: it is about the
   function the kernel has, and the copy is a second definition that
   reaches the generator from an untrusted build. Default: accept this; a
   root's executable tests (§7) run the program. A way to close it for
   well-founded recursion is to take no copy at all: the checked term is
   `fix F`, and `copy x := F x (fun y _ => copy y)` compiles, runs and
   recurses only where the termination proof says the argument is smaller
   (`examples/lean/DerivedCopy.lean`, two functions). Structural recursion
   has no such form yet, and the derived copy's speed is not measured.
7. Whether files must be Lean modules (§4.5). The rule came with the move
   to Lean 4.36, on the way to an earlier plan for §6.6 that needed it. The
   generator as built does not. Keeping it costs contributors a header and
   two keywords; dropping it means measuring the probe and the extension
   list again on plain files. Default: keep for now.
8. Performance attributes on contributed code (`@[inline]`,
   `@[specialize]`, instance priorities) do not reach the generated program
   (§6.6). Carrying them over would mean deciding, for each, that it cannot
   change results. Default: leave them out until a program is too slow.
9. Programs of a project with dependencies link every module in scope, used
   or not: 171 MB with all of Mathlib. Linking only what the program
   reaches means working out which modules' initialisers it needs.
   Default: leave it.
10. The extension list (§4.5) was measured on files that import `Init` and
    `Std`. Mathlib adds extensions of its own (`@[simps]`, `@[to_additive]`,
    `@[gcongr]`, `@[norm_num]` and others); a project that allows Mathlib
    has to decide which of them contributions may use
    (`gate.extra_extensions`). Not measured; the Mathlib test uses none.

11. Excision removes every link (§6.2). A link that uses nothing excised is
    still valid, and so is its record; removing only the links that reach
    an excised contribution would keep them. Default: remove all, and link
    again.
12. Credit for library files. A link covers the contributions whose terms
    it is made of (§5.5). A contribution whose library file is used by
    another, and whose own term is not, is not covered. Whether it should
    be is a question about credit (§9), deferred with the rest.

13. One C file per program. Lean's compiler emits one C file per module,
    and the build compiles them separately and keeps the objects. The
    generator rebuilds all contributed definitions a root reaches in one
    module, so they become one C file, compiled in one step and not reused
    between links. (The trusted modules beside it are compiled per module
    as usual.) Splitting it by contribution would restore parallel and
    incremental compilation, at the cost of a change to the generator.
    Default: leave it until the cost is measured on a large code base. The
    link's Lean file is not a concern: over 1,000 contributions it
    elaborates in 1.4 s.

14. A contribution whose build depends on where or when it runs. Building
    a file runs its code, and that code can look at the machine or the
    clock. One of the test pull requests of §6.7 built only where a certain
    directory exists; the gate's runner had it, so it was merged, and main
    then did not build on a machine without it. A file that stops building
    after a date would do the same to every machine. Kept builds hide this
    until they are gone. The bot now goes on without such a file, says
    whose it is, and can remove it (§6.8), and every build is shown the
    same paths and environment (§6.3), which stops this happening by
    accident. Decided: no more than that for now. What would close the
    rest: the system's directories from a fixed image, for a file that
    looks at them on purpose; and for a file whose build depends on the
    date, which is still accepted,
    keeping each contribution's compiled module from the gate's own
    build, for good and by digest, and never building the file again while
    the toolchain and what it imports stay the same. That is storage the
    project must have somewhere (a branch, a release, an object store), and
    it would also end the rebuilding of everything merged since the last
    job that could write the service's cache (§6.7).

Decided: contribution files may import each other (§4.6); a contribution's id
is its PR number, and an interface's is its PR number and name (§4.4); the
ledger is kept outside the project repository (§9), verification records
inside it (§6.2); the core is written in Lean and the shell in Python (§13);
library files are named by PR number and immutable (§5.4); file rules are
checked on the compiled module (§4.5); the program of a root is generated
from its checked terms where no contributed code runs, and is never taken
from a build (§6.6); a project's dependencies are prepared by the operator
and read-only to every build of contributed code (§6.3). For programs, the
alternative considered was to build code from
source in a build that cannot be interfered with, by restricting what
contribution files may import and refusing every command that runs code
before anything is elaborated. It would have split each contribution into a
restricted code file and a proof file, and is not needed.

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

As built (`RaveCore/`, importing nothing beyond `Init`): the model, status,
link, the gate decision, reading manifests back from main, the link check
and the excision set. The bot's step as one function is not there yet: the
Python bot sequences gate, merge and ledger entry itself, and each decision
in that sequence is the core's. `RaveCli/` is the JSON boundary.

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

Three pieces of Lean sit on the shell's side. None elaborates source text.

- The probe (`rave-probe`) reads a compiled module and reports its
  declarations, extension entries, axioms, imports and the type of its
  designated constant, after replaying it through the kernel (§4.5). It is
  small, and it is trusted, not proved.
- The exporter (`rave-export`) writes a link's term and what it depends on
  as text, with the recursive copies and the hints (§5.5, §6.6). It is not
  trusted: it reads an untrusted build, and what it writes is checked.
- The generator (`rave-gen`) makes a program's C from that text (§6.6). It
  is trusted, not proved, and is the largest trusted piece outside Lean
  itself: about 500 lines.

### 13.3 What is stated

Each statement is a claim this document already makes in prose, written as
a proposition in `RaveCore/Statements.lean`. None is proved yet. Each is
tested on generated inputs (§13.4).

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
- under the same assumption as the first, a refuted interface cannot be
  met;
- a merged `I → ⊥` refutes I, and a refutation passes back through a
  merged contribution whose other requirements are solved;
- nothing is refuted unless some merged contribution provides `⊥`;
- the contributions named for a refutation are merged and are enough for
  it;
- the refuted set computed once per request agrees with the definition on
  every interface, and the status lists exactly the refuted interfaces the
  project speaks of;
- after an excision, no remaining contribution imports a removed one;
- removing what does not build takes every file of each pull request with
  such a file and no file of any other, and beyond those only links and
  records.

Ranking (§8.4):

- the ranked work list is the work list in another order, and is in order;
- a solved interface has number 0, and one neither solved nor refuted a
  finite positive number;
- each number is the least of the interface's direct work and of each of
  its live plans, at those numbers;
- an entry whose direct work is priced has a score;
- claims only raise numbers;
- a plan that requires what it provides changes neither the work list nor
  any number, whatever else it requires.

Doubt (§8.4):

- a refuted interface has doubt number 0 and a solved one none; any other
  has one of at least 1 and at most the work to refute it directly;
- each doubt number is the least of refuting directly and of each step, at
  those numbers;
- looks that found nothing only raise doubt numbers, and dropped claims
  only lower them;
- what is recorded of doubt moves no proof number;
- the list for refuters is the work list in another order, and is in
  order;
- where an entry says to look is the entry's interface, or one that is
  neither solved nor refuted, whose number is that of refuting it
  directly and no more than the entry's.

The last of the ranking statements was false of the first two versions of the ranking, and
generated projects showed it: taking every interface without a number for
a leaf also made leaves of those that only waited for a circle, and
taking those on any circle did the same when the plan required an
ancestor as well.

Gate decision:

- an accepted PR changes no existing file and no protected path;
- every interface an accepted contribution names exists;
- an accepted contribution's declarations are in its own namespace;
- every file of an accepted PR is a clean module (§4.5): it was found, is a
  Lean module, and the kernel accepted it; its axioms, extension entries
  and imports are among those allowed; it declares no axiom, no opaque
  constant, and nothing unsafe except a compiler copy the probe confirmed,
  named after a safe declaration of the same module of the right kind; its
  private names are its own;
- an accepted PR came with exactly one probe answer for each of its files.

The last one is there because the others speak of every answer the gate
was given about a module. With two answers for one module the gate used to
read the first, and the namespace statement was false of such an input
(found by generating it). The gate now refuses it (`probe_ambiguous`), in
a link's probes as well; the shell does not send such input (§6.3).

Independence:

- two PRs each accepted against the same main are both still acceptable after
  the other merges, in either order.

This holds because everything a PR adds is named by its own number: its
paths and its namespaces cannot meet another PR's. A project that refuses
duplicate fills (§8.2) gives it up for two fills of one interface.

The proofs, when written, are to use the same axiom whitelist the project
imposes on contributions, and nothing else.

Not yet stated, and next:

- **The link check and its verdict** (`checkLink`, `judgeLink`): that an
  accepted link's `term` has the root's type and no requirement left, that
  every contributed module in its reach is clean on that build, and that
  records are written only on the judge's acceptance and for the covered
  contributions.
- **Excision removes nothing without cause.** The check tests it; the
  statement only says the result is closed under imports.

- **Link realizability, end to end.** The statements above are about the
  core's model: a selection it accepts has a term. The file the bot writes
  is text, and that this text elaborates to that term is an assumption
  about the backend: each line is `@Contrib.P<n>.term` applied to earlier
  lines, in the order of the contribution's requirements, with nothing left
  for elaboration to fill in. To state: a selection that passes the
  acyclicity and binding checks is rendered to lines that are closed, in
  dependency order, and typed by the manifests. The remaining assumption,
  that Lean elaborates an explicit application of constants as written, is
  then small and named.
- **Recursive copies (§6.6).** The generator uses a recursive copy
  `f._unsafe_rec` in place of `f` after the kernel accepts that `f`
  satisfies the copy's defining equation. The claim this is meant to
  support: when the program run with the copy returns a value, it is the
  value of `f`. The argument is that the copy computes the least fixed
  point of the same functional `f` is a fixed point of; it has to cover
  mutual recursion and copies passed as arguments, and it rests on the
  compiler erasing proofs and types without changing values, which is
  assumed as the rest of the compiler is. It is not proved, and it is a
  different claim from termination (§12, item 6), which is not made at
  all.

### 13.4 Order of work

Statements are written with the definitions, from the first day. Each is also
an executable check, run over scripted and fuzzed inputs; that is cheap and
finds most problems. Proofs come after the pilot, once the design has stopped
moving: a proof written before then would be redone.

The statements are in `RaveCore/Statements.lean`, none proved yet; their
executable forms are in `RaveCore/Checks.lean` and the generator in
`RaveCore/Fuzz.lean`.

Not proved, at any stage: the shell, the probe, the generator, the sandbox,
the Lean kernel and compiler, the strong-tier tools, GitHub.

## 14. Build order

1. **Core, gate and shell on a toy project.** Done (§11). The Lean core with
   its statements as executable checks, the probe, the compile tier, status,
   link, excision and the ledger, driven by scripted contributors including
   adversarial ones. It runs against a local bare repository, with the bot
   handing out PR numbers.
2. **Strong tier, on an executable root, and its program.** Done (§11). The
   program of a linked root is generated from the terms the judge was given
   (§6.6). The `PayAll` example is split into interface, plan and
   fill files under the layout of §4.4; the bot checks the linked root
   against the root interface with `lake comparator`; the link is reproduced
   from the recorded contribution ids alone. Comparator accepts a definition
   that is not a proposition, which the design depended on.
3. **The bot as a CI job** (§6.7). Built, and run on real pull requests
   of a test repository, and from a fork of a public one. Open: dependencies, and a main that does
   not build (§12, item 14).
4. **The state of the project, published** (§8.1), with claims (§8.2),
   the contributor's commands (§8.3), the ranking and the doubt number
   (§8.4), and the worker with the maintainer's loop (§8.5). Built. Contributions from hole-style
   files, with `vibe` as the first client, when a party needs them.
5. **Orchestrator adapter**: an open interface as the root goal of a private
   swarm. A swarm that can be started by a shell command is a worker's
   agent already (§8.5); what is left is one that keeps its own tree of
   subgoals and publishes parts of it as plans.
6. **Pilot**: a small verified library, three parties on different harnesses
   (two swarms on different model families, and single-agent `vibe`), a real
   repository and the real gate. A verified root alone shows little: one
   party could have done nearly all of it. So at least one run assigns the
   roles: A publishes a plan, B reduces one of its requirements through a
   second plan, C fills a leaf knowing only the published interface. Record
   where C needed something the interface did not say, which interfaces had
   to be replaced, and how much earlier work carried over. That measures
   whether a party can state a useful intermediate contract before it knows
   how another will meet it.
7. **Strong tier in the bot**, in both modes, with an excision exercised on
   purpose. The run on a link is built (step 2); the per-PR mode and an
   excision triggered by a strong-tier finding are not.
8. **Proofs** of the core's statements (§13.3).
9. Later: incentives, a second backend.
