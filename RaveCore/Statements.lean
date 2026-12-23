import RaveCore.Status
import RaveCore.Rank
import RaveCore.Link
import RaveCore.Gate
import RaveCore.Hold

/-!
# What is to be proved

Each statement is a claim the design document makes in prose, written as a
proposition about the definitions. None is proved yet. Each has an executable
counterpart in `RaveCore.Checks`, run over generated inputs.

The statements about status speak of a `World`: which interfaces can in fact
be met. The gate's promise is that every merged contribution is a true
judgment in the world. The statements say what follows.
-/

namespace Rave.Statements

/-- Which interfaces can in fact be met. -/
abbrev World := Iface → Prop

/-- The contribution is a true judgment: if everything it requires can be
met, so can what it provides. -/
def TrueIn (w : World) (c : Contribution) : Prop :=
  (∀ r, r ∈ c.requires → w r) → w c.provides

/-- If every merged judgment is true, every solved interface can be met. -/
def solved_sound_stmt : Prop :=
  ∀ (w : World) (cs : List Contribution), (∀ c, c ∈ cs → TrueIn w c) →
    ∀ i, solved cs i = true → w i

/-- If every merged judgment is true and `⊥` cannot be met, there is no
alarm. So an alarm means some merged judgment is false. -/
def no_false_alarm_stmt : Prop :=
  ∀ (w : World) (cs : List Contribution), (∀ c, c ∈ cs → TrueIn w c) → ¬ w bottom →
    (status [] cs).alarm = false

/-- Every witness names a merged contribution that provides the interface and
whose requirements were established in strictly earlier rounds. -/
def witness_grounded_stmt : Prop :=
  ∀ (cs : List Contribution) (x : Witness), x ∈ witnesses cs →
    ∃ c, c ∈ cs ∧ c.id = x.contrib ∧ c.provides = x.iface ∧
      ∀ r, r ∈ c.requires → ∃ y, y ∈ witnesses cs ∧ y.iface = r ∧ y.round < x.round

/-- The computation stops at a fixpoint: nothing merged could establish
anything further. -/
def witnesses_closed_stmt : Prop :=
  ∀ (cs : List Contribution) (c : Contribution), c ∈ cs → ready (witnesses cs) c = false

/-- Merging never makes a solved interface unsolved. -/
def merge_monotone_stmt : Prop :=
  ∀ (cs : List Contribution) (c : Contribution) (i : Iface),
    solved cs i = true → solved (cs ++ [c]) i = true

/-- A link is well formed: its last binding is the root's, and each binding
names a merged contribution providing its interface, applied to interfaces
bound earlier. -/
def WellFormedLink (cs : List Contribution) (root : Iface) (bs : List Binding) : Prop :=
  (∃ b, bs.getLast? = some b ∧ b.iface = root) ∧
  ∀ (k : Nat) (b : Binding), bs[k]? = some b →
    (∃ c, c ∈ cs ∧ c.id = b.contrib ∧ c.provides = b.iface ∧ c.requires = b.args) ∧
    ∀ a, a ∈ b.args → ∃ j b', j < k ∧ bs[j]? = some b' ∧ b'.iface = a

/-- The default link exists for every solved interface. With plans that form
a cycle, too: it follows witnesses. -/
def default_link_exists_stmt : Prop :=
  ∀ (cs : List Contribution) (i : Iface), solved cs i = true → (defaultLink cs i).isSome = true

/-- Whatever selection is used, a link the core returns is well formed. In
particular a cyclic selection yields none. -/
def link_well_formed_stmt : Prop :=
  ∀ (cs : List Contribution) (sel : Selection) (root : Iface) (bs : List Binding),
    link cs sel root = some bs → WellFormedLink cs root bs

/-- A root that is neither solved nor refuted is on the work list. -/
def root_on_work_list_stmt : Prop :=
  ∀ (roots : List Iface) (cs : List Contribution) (r : Iface), r ∈ roots →
    solved cs r = false → refuted cs r = false → r ∈ (status roots cs).open_

/-- Nothing on the work list is solved or refuted. -/
def work_list_open_stmt : Prop :=
  ∀ (roots : List Iface) (cs : List Contribution) (i : Iface), i ∈ (status roots cs).open_ →
    solved cs i = false ∧ refuted cs i = false

/-- If every merged judgment is true and `⊥` cannot be met, a refuted
interface cannot be met. -/
def refuted_sound_stmt : Prop :=
  ∀ (w : World) (cs : List Contribution), (∀ c, c ∈ cs → TrueIn w c) → ¬ w bottom →
    ∀ i, refuted cs i = true → ¬ w i

/-- A merged contribution of the shape `i → ⊥` refutes `i`. -/
def refuted_direct_stmt : Prop :=
  ∀ (cs : List Contribution) (c : Contribution) (i : Iface), c ∈ cs →
    c.provides = bottom → c.requires = [i] → refuted cs i = true

/-- A refutation passes back through a merged contribution: if what it
provides is refuted, and all it requires other than `i` is solved, then `i`
is refuted. So refuting something that follows from an interface refutes
the interface. -/
def refuted_back_stmt : Prop :=
  ∀ (cs : List Contribution) (c : Contribution) (i : Iface), c ∈ cs →
    (∀ r, r ∈ c.requires → r = i ∨ solved cs r = true) →
    refuted cs c.provides = true → refuted cs i = true

/-- Nothing is refuted without a merged contribution that provides `⊥`. -/
def refuted_needs_bottom_stmt : Prop :=
  ∀ (cs : List Contribution) (i : Iface), i ≠ bottom → refuted cs i = true →
    ∃ c, c ∈ cs ∧ c.provides = bottom

/-- The contributions named for a refutation are merged, and are enough
for it: with only them, the interface is still refuted. -/
def refutation_enough_stmt : Prop :=
  ∀ (cs : List Contribution) (i : Iface), refuted cs i = true →
    (∀ k, k ∈ refutation cs i → ∃ c, c ∈ cs ∧ c.id = k) ∧
    refuted (cs.filter fun c => (refutation cs i).contains c.id) i = true

/-- The facts computed once say of every interface what `refuted` says. -/
def facts_refuted_stmt : Prop :=
  ∀ (cs : List Contribution) (i : Iface), (facts cs).isRefuted i = refuted cs i

/-- The status lists the refuted interfaces among those the roots and the
contributions speak of. -/
def status_refuted_stmt : Prop :=
  ∀ (roots : List Iface) (cs : List Contribution) (i : Iface),
    i ∈ (status roots cs).refuted ↔ (i ∈ ifacesIn roots cs ∧ refuted cs i = true)

/-- The ranked work list is the work list in another order. Estimates and
claims move entries and never add or drop one. -/
def rank_same_list_stmt : Prop :=
  ∀ (roots : List Iface) (cs : List Contribution) (g : Guidance),
    ((rank roots cs g).map (·.iface)).Perm (status roots cs).open_

/-- The ranked list is in order: each entry is before the next. -/
def rank_ordered_stmt : Prop :=
  ∀ (roots : List Iface) (cs : List Contribution) (g : Guidance) (k : Nat) (a b : Entry),
    (rank roots cs g)[k]? = some a → (rank roots cs g)[k + 1]? = some b → before a b = true

/-- A solved interface has no work left. One neither solved nor refuted
has a finite, positive number: whatever plans are merged, it can still be
solved directly or through a plan that leads somewhere. -/
def numbers_of_open_stmt : Prop :=
  ∀ (roots : List Iface) (cs : List Contribution) (g : Guidance) (i : Iface), i ∈ ifacesIn roots cs →
    (solved cs i = true → numberOf (numbers roots cs g) i = some 0) ∧
    (solved cs i = false → refuted cs i = false →
      ∃ k, 1 ≤ k ∧ numberOf (numbers roots cs g) i = some k)

/-- The numbers are what they are defined from: each is the least of
solving the interface directly and of each live plan, at these numbers. -/
def numbers_fixpoint_stmt : Prop :=
  ∀ (roots : List Iface) (cs : List Contribution) (g : Guidance) (i : Iface), i ∈ ifacesIn roots cs →
    numberOf (numbers roots cs g) i =
      numberAt cs (facts cs) g (leavesOf roots cs g) (numbers roots cs g) i

/-- An entry whose direct work is priced has a score: some way to a root
passes through it, at a finite amount of work. -/
def rank_scored_stmt : Prop :=
  ∀ (roots : List Iface) (cs : List Contribution) (g : Guidance) (e : Entry), e ∈ rank roots cs g →
    e.direct.isSome = true → e.score.isSome = true

/-- Claims only raise numbers. -/
def claims_raise_stmt : Prop :=
  ∀ (roots : List Iface) (cs : List Contribution) (g : Guidance) (i : Iface),
    Cost.le (numberOf (numbers roots cs { g with claims := [] }) i) (numberOf (numbers roots cs g) i) = true

/-- A plan that requires what it provides puts nothing on the work list and
changes no number, whatever else it requires. So it is no way to fill the
list or to push an interface down it. -/
def circular_plan_inert_stmt : Prop :=
  ∀ (roots : List Iface) (cs : List Contribution) (g : Guidance) (c : Contribution),
    c.provides ≠ bottom → c.provides ∈ c.requires →
    (status roots (cs ++ [c])).open_ = (status roots cs).open_ ∧
    ∀ i, i ∈ ifacesIn roots cs →
      numberOf (numbers roots (cs ++ [c]) g) i = numberOf (numbers roots cs g) i

/-- A refuted interface has no doubt left and a solved one cannot be
doubted. Any other has a doubt number of at least one and at most the work
to refute it directly. -/
def doubt_of_open_stmt : Prop :=
  ∀ (roots : List Iface) (cs : List Contribution) (g : Guidance) (i : Iface), i ∈ ifacesIn roots cs →
    (refuted cs i = true → numberOf (doubtNumbers roots cs g) i = some 0) ∧
    (refuted cs i = false → solved cs i = true → numberOf (doubtNumbers roots cs g) i = none) ∧
    (refuted cs i = false → solved cs i = false →
      ∃ k, 1 ≤ k ∧ k ≤ doubtDirect g i ∧ numberOf (doubtNumbers roots cs g) i = some k)

/-- The doubt numbers are what they are defined from. -/
def doubt_fixpoint_stmt : Prop :=
  ∀ (roots : List Iface) (cs : List Contribution) (g : Guidance) (i : Iface), i ∈ ifacesIn roots cs →
    numberOf (doubtNumbers roots cs g) i =
      doubtAt cs (facts cs) g (numbers roots cs g) (doubtNumbers roots cs g) i

/-- Looking and finding nothing only raises doubt numbers, and claims that
came to nothing only lower them. -/
def doubt_evidence_stmt : Prop :=
  ∀ (roots : List Iface) (cs : List Contribution) (g : Guidance) (i : Iface),
    Cost.le (numberOf (doubtNumbers roots cs { g with looks := [] }) i)
      (numberOf (doubtNumbers roots cs g) i) = true ∧
    Cost.le (numberOf (doubtNumbers roots cs g) i)
      (numberOf (doubtNumbers roots cs { g with dropped := [] }) i) = true

/-- What is recorded of doubt moves no proof number, and the ranked list is
the work list whatever it says (`rank_same_list_stmt`). -/
def doubt_inert_stmt : Prop :=
  ∀ (roots : List Iface) (cs : List Contribution) (g : Guidance),
    numbers roots cs g = numbers roots cs { g with doubts := [], dropped := [], looks := [] }

/-- The list for refuters is the work list in another order, the more
doubtful first. -/
def doubtful_list_stmt : Prop :=
  ∀ (roots : List Iface) (cs : List Contribution) (g : Guidance),
    ((doubtful roots cs g).map (·.iface)).Perm (status roots cs).open_ ∧
    ∀ (k : Nat) (a b : Doubt), (doubtful roots cs g)[k]? = some a → (doubtful roots cs g)[k + 1]? = some b →
      a.before b = true

/-- Where an entry says to look is the entry's interface, or an interface
that is neither solved nor refuted, whose doubt number is that of refuting
it directly and is no more than the entry's. -/
def doubtful_target_stmt : Prop :=
  ∀ (roots : List Iface) (cs : List Contribution) (g : Guidance) (e : Doubt), e ∈ doubtful roots cs g →
    e.target = e.iface ∨
    (solved cs e.target = false ∧ refuted cs e.target = false ∧
     numberOf (doubtNumbers roots cs g) e.target = some (doubtDirect g e.target) ∧
     Cost.le (numberOf (doubtNumbers roots cs g) e.target) e.number = true)

/-- Removing the pull requests whose files did not build takes every file
of each such pull request, no file of another, and outside the contributed
directories only links and records. -/
def remove_whole_stmt : Prop :=
  ∀ (files missing : List String) (f : String), f ∈ files →
    (∀ n, prOf f = some n → (f ∈ removePaths files (prsOf missing) ↔ n ∈ prsOf missing)) ∧
    (prOf f = none → f ∈ removePaths files (prsOf missing) →
      hasPrefix "Link/" f = true ∨ hasPrefix "verified/" f = true)

/-- After an excision no remaining contribution imports a removed one. -/
def excise_closed_stmt : Prop :=
  ∀ (cs : List Contribution) (id : Nat) (c : Contribution), c ∈ excise cs id →
    ∀ k, k ∈ c.imports → k ∉ exciseSet cs id

/-- An accepted PR only adds regular files, at paths that carry its own
number and did not exist. -/
def accept_additive_stmt : Prop :=
  ∀ (inp : GateInput) (a : Accepted), gate inp = .accept a →
    ∀ ch, ch ∈ inp.changes →
      ch.status = "A" ∧ ch.mode = "100644" ∧ ch.path ∉ inp.baseFiles ∧
      ∃ t, parseTarget ch.path = some t ∧ t.number = inp.pr

/-- Every interface an accepted contribution names exists: it is a root, in
the base tree, or introduced by the same PR. Only `provides` may be `⊥`. -/
def accept_known_stmt : Prop :=
  ∀ (inp : GateInput) (a : Accepted) (m : Contribution), gate inp = .accept a →
    a.manifest = some m →
    m.id = inp.pr ∧
    (∀ r, r ∈ m.requires → r ∈ inp.roots ∨ r ∈ ifacesOf inp.baseFiles ∨ r ∈ a.ifaces) ∧
    (m.provides = bottom ∨ m.provides ∈ inp.roots ∨ m.provides ∈ ifacesOf inp.baseFiles ∨
      m.provides ∈ a.ifaces)

/-- Every public declaration of an accepted module is in the module's own
namespace. -/
def accept_namespace_stmt : Prop :=
  ∀ (inp : GateInput) (a : Accepted), gate inp = .accept a →
    ∀ ch t p, ch ∈ inp.changes → parseTarget ch.path = some t →
      p ∈ inp.probes → p.module = t.module →
      ∀ d, d ∈ p.decls → d.isPrivate = false → inNamespace t.module d.name = true

/-- What the gate takes for a copy Lean's compiler made: the probe confirmed
it, and it is named after a safe declaration of the same module of the kind
such a copy is made for. A recursive function's copy is `f._unsafe_rec`; an
inductive type's index reader is `T.ctorIdx._impl`. -/
def ConfirmedCopy (p : Probe) (d : Decl) : Prop :=
  d.twinOk = true ∧ d.kind = "def" ∧
    ∃ g, g ∈ p.decls ∧ g.isUnsafe = false ∧
      ((d.name = g.name ++ "._unsafe_rec" ∧ g.kind = "def") ∨
       (d.name = g.name ++ ".ctorIdx._impl" ∧ g.kind = "inductive"))

/-- The file rules, as what they establish about one compiled module: it
was found, is a Lean module, and the kernel accepted it; its axioms,
extension entries and imports are among those allowed; it declares no
axiom, no opaque constant and no quotient primitive; whatever it declares
that is unsafe is a confirmed compiler copy; and its private names are its
own. -/
def CleanModule (cfg : Config) (t : Target) (p : Probe) : Prop :=
  p.found = true ∧ p.isModule = true ∧ p.replayOk = true ∧
  (∀ x, x ∈ p.axioms → x ∈ cfg.axioms) ∧
  (∀ e, e ∈ p.extensions → e ∈ cfg.extensions) ∧
  (∀ i, i ∈ p.imports → importAllowed cfg t i = true) ∧
  ∀ d, d ∈ p.decls →
    d.kind ≠ "axiom" ∧ d.kind ≠ "opaque" ∧ d.kind ≠ "quot" ∧
    (d.isUnsafe = true → ConfirmedCopy p d) ∧
    (d.isPrivate = true → ∃ rest, d.name = "_private." ++ t.module ++ ".0." ++ rest)

/-- Every file of an accepted PR was probed, and every answer the gate was
given about it is that of a clean module. The second half is about every
answer, not one of them: the gate takes no input in which the answers about
a module differ. -/
def accept_clean_stmt : Prop :=
  ∀ (inp : GateInput) (a : Accepted), gate inp = .accept a →
    ∀ ch t, ch ∈ inp.changes → parseTarget ch.path = some t →
      (∃ p, p ∈ inp.probes ∧ p.module = t.module) ∧
      ∀ p, p ∈ inp.probes → p.module = t.module → CleanModule inp.config t p

/-- The gate reads one answer per module: an accepted PR came with exactly
one probe for each of its files. -/
def accept_probed_once_stmt : Prop :=
  ∀ (inp : GateInput) (a : Accepted), gate inp = .accept a →
    ∀ ch t, ch ∈ inp.changes → parseTarget ch.path = some t →
      (inp.probes.filter (·.module == t.module)).length = 1

/-- Two PRs accepted against the same base: each is accepted, with the same
result, against the base extended by the other. -/
def independence_stmt : Prop :=
  ∀ (a b : GateInput) (ra rb : Accepted),
    a.pr ≠ b.pr → a.baseFiles = b.baseFiles → a.roots = b.roots → a.config = b.config →
    gate a = .accept ra → gate b = .accept rb →
    gate { b with baseFiles := b.baseFiles ++ a.changes.map (·.path) } = .accept rb

/-- A link's challenge imports specification modules of main and nothing
else, whatever the shell says the link reaches; and it imports every
specification module the link does reach. -/
def challenge_spec_only_stmt : Prop :=
  ∀ (files reached : List String) (m : String),
    (m ∈ challengeModules files reached ↔ m ∈ specModules files ∧ m ∈ reached)

/-- A contribution that is not released by a maintainer is merged exactly
when every required check's newest run for the commit is over and succeeded,
and the pull request carries no label that holds it. -/
def merge_now_stmt : Prop :=
  ∀ (rule : MergeRule) (runs : List CheckRun) (labels : List String),
    (mergeNow rule runs labels false = true ↔
      (∀ c, c ∈ rule.requireChecks →
        ∃ r, newestRun runs c = some r ∧ r.status = "completed" ∧ r.conclusion = "success")
      ∧ (∀ l, l ∈ rule.holdLabels → l ∉ labels))

/-- A project that asks for nothing holds nothing: the rule that `rave.toml`
without a `[merge]` section gives merges whatever the gate accepts. -/
def no_rule_no_hold_stmt : Prop :=
  ∀ (runs : List CheckRun) (labels : List String) (past : Bool),
    mergeNow {} runs labels past = true

/-- A run of another check, whatever it says, changes nothing: the decision
reads the runs of the checks the rule names and no others. -/
def other_checks_ignored_stmt : Prop :=
  ∀ (rule : MergeRule) (runs : List CheckRun) (labels : List String) (extra : CheckRun),
    extra.name ∉ rule.requireChecks →
    holdReasons rule (runs ++ [extra]) labels = holdReasons rule runs labels

end Rave.Statements
