import RaveCore.Checks

/-!
# Generated inputs for the checks

A small deterministic generator and a runner. `run seed n` generates `n`
cases of each family and returns the failures (which should be none) and
counts of how often each antecedent was met, so that a clean run can be told
from a run that tested nothing.
-/

namespace Rave.Fuzz

abbrev G := StateM Nat

def below (n : Nat) : G Nat := do
  let g := ((← get) * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
  set g
  return (g / 4294967296) % (if n == 0 then 1 else n)

def oneIn (n : Nat) : G Bool := return (← below n) == 0

def pickFrom {α} [Inhabited α] (xs : List α) : G α := do
  return xs.getD (← below xs.length) default

def subsetOf {α} (xs : List α) (oneInN : Nat) : G (List α) :=
  xs.filterM fun _ => oneIn oneInN

/-! ## Projects -/

structure Case where
  ifaces : List Iface
  roots : List Iface
  cs : List Contribution
  world : List Iface
  deriving Repr

def genContribution (ifaces : List Iface) (id : Nat) : G Contribution := do
  let imports ← subsetOf (List.range id |>.filter (· ≥ 1)) 4
  let verified ← oneIn 2
  if ← oneIn 8 then
    return { id, provides := bottom, requires := [← pickFrom ifaces], imports, verified }
  let n ← pickFrom [0, 0, 0, 1, 1, 2]
  let requires ← (List.range n).mapM fun _ => pickFrom ifaces
  return { id, provides := ← pickFrom ifaces, requires, imports, verified }

def genCase : G Case := do
  let ifaces := (List.range (2 + (← below 5))).map fun k => s!"I{k}"
  let cs ← (List.range (← below 10)).mapM fun k => genContribution ifaces (k + 1)
  let roots := ifaces.take (1 + (← below 2))
  let world ← subsetOf ifaces 2
  return { ifaces, roots, cs, world }

/-- A project with more plans than fills, and plans of several
requirements: what the ranking is about. -/
def genPlanCase : G Case := do
  let ifaces := (List.range (3 + (← below 7))).map fun k => s!"I{k}"
  let cs ← (List.range (← below 13)).mapM fun k => do
    let id := k + 1
    if ← oneIn 12 then
      return { id, provides := bottom, requires := [← pickFrom ifaces], imports := [], verified := false }
    let n ← pickFrom [0, 1, 1, 2, 2, 3]
    let requires ← (List.range n).mapM fun _ => pickFrom ifaces
    return ({ id, provides := ← pickFrom ifaces, requires, imports := [], verified := false } : Contribution)
  return { ifaces, roots := ifaces.take (1 + (← below 2)), cs, world := [] }

def genGuidance (c : Case) : G Guidance := do
  let estimated ← subsetOf c.ifaces 4
  let estimates ← estimated.mapM fun i => do return (i, 1 + (← below 5))
  let claimed ← subsetOf c.ifaces 3
  let claims ← claimed.mapM fun i => do return (i, 1 + (← below 2))
  let doubted ← subsetOf c.ifaces 2
  let doubts ← doubted.mapM fun i => do return (i, 1 + (← below 5))
  let dropped ← (← subsetOf c.ifaces 3).mapM fun i => do return (i, 1 + (← below 4))
  let looks ← (← subsetOf c.ifaces 3).mapM fun i => do return (i, 1 + (← below 3))
  return { estimates, claims, penalty := ← below 4, doubts, dropped, looks }

def genSelection (c : Case) : G Selection :=
  c.ifaces.filterMapM fun i => do
    let providers := (c.cs.filter (·.provides == i)).map (·.id)
    if providers.isEmpty then return none else return some (i, ← pickFrom providers)

/-- The selection that takes the first merged provider of each interface:
the default the design first proposed, kept as a control. -/
def firstMerged (c : Case) : Selection :=
  c.ifaces.filterMap fun i => (c.cs.find? (·.provides == i)).map fun k => (i, k.id)

/-! ## Pull requests -/

def baseFiles : List String :=
  ["rave.toml", "Spec/Root.lean", "Iface/P1/A.lean", "Iface/P1/B.lean", "Contrib/P2.lean",
   "Lib/P3/Util.lean"]

def cfg : Config :=
  { axioms := ["propext", "Quot.sound"], extensions := ["e1", "e2", "e3"],
    importRoots := ["Init", "Std"], setRefutations := false }

/-- The copies Lean's compiler makes for itself, as an honest module has
them: of a recursive function, of a private one, and the index reader of an
inductive type. Each is unsafe, and confirmed by the probe. -/
def compilerCopies (mod : String) : G (List Decl) := do
  let mut ds := []
  if ← oneIn 3 then
    ds := ds ++ [⟨mod ++ ".aux._unsafe_rec", "def", true, false, true⟩]
  if ← oneIn 4 then
    ds := ds ++ [⟨"_private." ++ mod ++ ".0.go", "def", false, true, false⟩,
                 ⟨"_private." ++ mod ++ ".0.go._unsafe_rec", "def", true, true, true⟩]
  if ← oneIn 3 then
    ds := ds ++ [⟨mod ++ ".T", "inductive", false, false, false⟩,
                 ⟨mod ++ ".T.ctorIdx._impl", "def", true, false, true⟩]
  return ds

def cleanProbe (mod : String) (imports : List String) : G Probe := do
  return { module := mod, found := true, imports := "Init" :: imports, replayOk := true,
           decls := [⟨mod ++ ".aux", "def", false, false, false⟩, ⟨"_private." ++ mod ++ ".0.h", "theorem", false, true, false⟩]
             ++ (← compilerCopies mod),
           extensions := ← subsetOf cfg.extensions 2, axioms := ← subsetOf cfg.axioms 2,
           self := none, term := none }

def sortFacts : ConstFacts :=
  { kind := "def", levelParams := 0, isSort := true, domains := [], result := ⟨none⟩, dependent := false }

def genPR (pr : Nat) : G GateInput := do
  let shape ← below 5
  let newNames ← subsetOf ["X", "Y"] (if shape == 0 then 1 else 3)
  let newIfaces := if shape == 4 then [] else newNames.map fun n => s!"Iface.P{pr}.{n}"
  let known := ["Spec.Root", "Iface.P1.A", "Iface.P1.B"] ++ newIfaces
  let mut changes : List Change := []
  let mut probes : List Probe := []
  for n in (if shape == 4 then [] else newNames) do
    changes := changes ++ [⟨s!"Iface/P{pr}/{n}.lean", "A", "100644"⟩]
    let p ← cleanProbe s!"Iface.P{pr}.{n}" ["Spec.Root"]
    probes := probes ++ [{ p with self := some sortFacts,
                                  decls := ⟨p.module, "def", false, false, false⟩ :: p.decls }]
  if shape == 1 || shape == 2 || shape == 3 then
    changes := changes ++ [⟨s!"Contrib/P{pr}.lean", "A", "100644"⟩]
    let n ← pickFrom [0, 0, 1, 1, 2]
    let requires ← (List.range n).mapM fun _ => pickFrom known
    let provides ← if ← oneIn 6 then pure bottom else pickFrom known
    let requires := if provides == bottom then requires.take 1 else requires
    let p ← cleanProbe s!"Contrib.P{pr}" (if ← oneIn 2 then ["Contrib.P2", "Iface.P1.A"] else ["Lib.P3.Util"])
    let facts : ConstFacts :=
      { kind := "def", levelParams := 0, isSort := false,
        domains := requires.map fun r => ⟨some r⟩,
        result := ⟨some provides⟩, dependent := false }
    probes := probes ++ [{ p with term := some facts }]
  if shape == 4 || changes.isEmpty then
    changes := changes ++ [⟨s!"Lib/P{pr}/Lemmas.lean", "A", "100644"⟩]
    probes := probes ++ [← cleanProbe s!"Lib.P{pr}.Lemmas" ["Lib.P3.Util"]]
  return { pr, changes, baseFiles, roots := ["Spec.Root"], config := cfg,
           buildOk := some true, probes }

def mapLast {α} (f : α → α) : List α → List α
  | [] => []
  | [x] => [f x]
  | x :: xs => x :: mapLast f xs

/-- One way a PR can be wrong. Each is something the gate must refuse or
that must leave the checked properties intact. -/
def mutate (inp : GateInput) : G GateInput := do
  let onChange (f : Change → Change) : GateInput := { inp with changes := mapLast f inp.changes }
  let onProbe (f : Probe → Probe) : GateInput := { inp with probes := mapLast f inp.probes }
  let onTerm (f : ConstFacts → ConstFacts) : GateInput := onProbe fun p => { p with term := p.term.map f }
  let addDecl (f : Probe → Decl) : GateInput := onProbe fun p => { p with decls := p.decls ++ [f p] }
  match ← below 40 with
  | 0 => return onChange fun c => { c with status := "M" }
  | 1 => return onChange fun c => { c with status := "D" }
  | 2 => return onChange fun c => { c with mode := "120000" }
  | 3 => return onChange fun c => { c with mode := "160000" }
  | 4 => return onChange fun c => { c with path := "Spec/Root.lean" }
  | 5 => return onChange fun c => { c with path := "rave.toml", status := "M" }
  | 6 => return onChange fun c => { c with path := s!"Contrib/P{inp.pr + 1}.lean" }
  | 7 => return onChange fun c => { c with path := "Contrib/P2.lean" }
  | 8 => return onChange fun c => { c with path := s!"Contrib/P0{inp.pr}.lean" }
  | 9 => return onChange fun c => { c with path := s!"Iface/P{inp.pr}/bad-name.lean" }
  | 10 => return { inp with changes := inp.changes ++ [⟨s!"Lib/P{inp.pr}/Extra.lean", "A", "100644"⟩] }
  | 11 => return { inp with buildOk := some false }
  | 12 => return { inp with buildOk := none }
  | 13 => return { inp with probes := inp.probes.dropLast }
  | 14 => return onProbe fun p => { p with replayOk := false }
  | 15 => return onProbe fun p => { p with decls := p.decls ++ [⟨p.module ++ ".ax", "axiom", false, false, false⟩] }
  | 16 =>
    let twin := (← oneIn 2)
    return onProbe fun p => { p with decls := p.decls ++
      [⟨p.module ++ (if twin then ".aux._unsafe_rec" else ".u"), "def", true, false, false⟩] }
  | 17 => return onProbe fun p => { p with decls := p.decls ++ [⟨"helper", "theorem", false, false, false⟩] }
  | 18 => return onProbe fun p => { p with extensions := p.extensions ++ ["Lean.Parser.parserExtension"] }
  | 19 => return onProbe fun p => { p with axioms := p.axioms ++ ["sorryAx"] }
  | 20 => return onProbe fun p => { p with imports := p.imports ++ ["Link.R0"] }
  | 21 => return onTerm fun t => { t with dependent := true }
  | 22 => return onTerm fun t => { t with domains := t.domains ++ [⟨none⟩] }
  | 23 => return onTerm fun t => { t with domains := t.domains ++ [⟨some "Iface.P99.Nope"⟩] }
  | 24 => return onTerm fun t => { t with domains := [⟨some "Iface.P1.A"⟩, ⟨some "Iface.P1.B"⟩], result := ⟨some bottom⟩ }
  -- Unsafe code dressed as a compiler copy. Each says the probe confirmed
  -- it; none stands for a safe declaration of the right kind in the module.
  | 25 => return addDecl fun p => ⟨p.module ++ ".nothing._unsafe_rec", "def", true, false, true⟩
  | 26 => return addDecl fun p => ⟨"_private." ++ p.module ++ ".0.h._unsafe_rec", "def", true, true, true⟩
  | 27 => return addDecl fun p => ⟨p.module ++ ".aux.ctorIdx._impl", "def", true, false, true⟩
  | 28 => return addDecl fun p => ⟨p.module ++ ".aux._unsafe_rec", "theorem", true, false, true⟩
  | 29 => return addDecl fun _ => ⟨"Other.M.aux._unsafe_rec", "def", true, false, true⟩
  | 30 => return onProbe fun p => { p with decls := p.decls ++
      [⟨p.module ++ ".v", "def", true, false, false⟩, ⟨p.module ++ ".v._unsafe_rec", "def", true, false, true⟩] }
  | 31 => return addDecl fun p => ⟨p.module ++ ".o", "opaque", false, false, false⟩
  | 32 => return addDecl fun p => ⟨p.module ++ ".q", "quot", false, false, false⟩
  | 33 => return addDecl fun _ => ⟨"_private.Other.M.0.h", "theorem", false, true, false⟩
  | 34 => return onProbe fun p => { p with isModule := false }
  | 35 => return onProbe fun p => { p with found := false }
  -- Two answers for one module: a bad one before the good one, and after.
  | 36 =>
    let bad := fun (p : Probe) => { p with axioms := p.axioms ++ ["sorryAx"] }
    match inp.probes.getLast? with
    | some p => return { inp with probes := if ← oneIn 2 then bad p :: inp.probes else inp.probes ++ [bad p] }
    | none => return inp
  | 37 =>
    let bad := fun (p : Probe) => { p with decls := p.decls ++ [⟨"helper", "theorem", false, false, false⟩] }
    match inp.probes.getLast? with
    | some p => return { inp with probes := inp.probes ++ [bad p] }
    | none => return inp
  | _ => return onTerm fun t => { t with domains := t.domains ++ [⟨some bottom⟩] }

/-! ## Runner -/

structure Report where
  failures : List String := []
  /-- How often each antecedent was met. -/
  counts : List (String × Nat) := []
  deriving Repr

def Report.count (r : Report) (name : String) (hit : Bool := true) : Report :=
  if !hit then r
  else if r.counts.any (·.1 == name) then
    { r with counts := r.counts.map fun (n, k) => if n == name then (n, k + 1) else (n, k) }
  else { r with counts := r.counts ++ [(name, 1)] }

def Report.check (r : Report) (name : String) (seed : Nat) (ok : Bool) : Report :=
  if ok then r else { r with failures := r.failures ++ [s!"{name} seed={seed}"] }

def caseRound (seed : Nat) (r : Report) : Report := Id.run do
  let ((c, sel, extra, planned, pg), _) := (do
      let c ← genCase
      let sel ← genSelection c
      let extra ← genContribution c.ifaces (c.cs.length + 1)
      let planned ← genPlanCase
      let pg ← genGuidance planned
      return (c, sel, extra, planned, pg)).run seed
  let mut r := r
  let honest := c.cs.filter (Checks.trueIn c.world)
  r := r.check "sound" seed (Checks.soundIn c.world honest)
  r := r.count "sound: something solved" !(witnesses honest).isEmpty
  r := r.check "witness_grounded" seed (Checks.witnessGrounded c.cs)
  r := r.check "witness_unique" seed (Checks.witnessUnique c.cs)
  r := r.check "witnesses_closed" seed (Checks.witnessesClosed c.cs)
  r := r.check "merge_monotone" seed (Checks.mergeMonotone c.cs extra)
  r := r.check "default_link_exists" seed (Checks.defaultLinkExists c.cs)
  r := r.count "alarm" (status c.roots c.cs).alarm
  r := r.count "root solved" !(status c.roots c.cs).solvedRoots.isEmpty
  for i in c.ifaces do
    r := r.check "link_well_formed" seed (Checks.linkWellFormed c.cs sel i)
    r := r.check "link_well_formed(default)" seed
      (Checks.linkWellFormed c.cs (selectionOfWitnesses (witnesses c.cs)) i)
    r := r.count "link: a random selection is refused" (solved c.cs i && (link c.cs sel i).isNone)
    -- Control: taking the first merged provider fails to link something solved.
    r := r.count "control: first-merged cannot link a solved interface"
      (solved c.cs i && (link c.cs (firstMerged c) i).isNone)
  -- Refutations, direct and derived, on both projects. `Spec.Other` is an
  -- interface nothing speaks of.
  r := r.check "refuted_sound" seed (Checks.refutedSound c.world honest c.ifaces)
  for p in [c, planned] do
    r := r.check "refuted_steps" seed (Checks.refutedSteps p.cs)
    r := r.check "refuted_facts" seed (Checks.refutedFacts p.roots p.cs ("Spec.Other" :: p.ifaces))
    let direct := fun i => p.cs.any fun k => k.provides == bottom && k.requires == [i]
    let derived := (status p.roots p.cs).refuted.filter fun i => !direct i
    r := r.count "refuted: something is" !(status p.roots p.cs).refuted.isEmpty
    r := r.count "refuted: by what follows from it, with no refutation of its own"
      (!(status p.roots p.cs).alarm && !derived.isEmpty)
    r := r.count "refuted: through more than one contribution"
      (!(status p.roots p.cs).alarm && (status p.roots p.cs).refutations.any fun (_, used) => used.length > 1)
    r := r.count "refuted: a plan is dead by a derived refutation"
      (!(status p.roots p.cs).alarm && p.cs.any fun k => dead (facts p.cs) k && k.requires.all fun i => !direct i)
  r := r.count "refuted, honest: something is" (c.ifaces.any (refuted honest))
  r := r.check "work_list" seed (Checks.workList c.roots c.cs)
  r := r.count "work list not empty" !(status c.roots c.cs).open_.isEmpty
  r := r.count "work list: a plan that requires what it provides"
    (c.cs.any fun k => k.provides != bottom && k.requires.contains k.provides)
  -- The ranking, with and without estimates and claims, on this project
  -- and on one with more plans.
  for (c, g) in [(c, pg), (planned, pg), (planned, { pg with estimates := [] }), (planned, {})] do
    r := r.check "rank_list" seed (Checks.rankList c.roots c.cs g)
    r := r.check "numbers_sound" seed (Checks.numbersSound c.roots c.cs g)
    r := r.check "rank_scored" seed (Checks.rankScored c.roots c.cs g)
    r := r.check "claims_raise" seed (Checks.claimsRaise c.roots c.cs g)
    r := r.check "doubt_sound" seed (Checks.doubtSound c.roots c.cs g)
    r := r.check "doubtful_list" seed (Checks.doubtfulList c.roots c.cs g)
    for i in c.ifaces do
      r := r.check "circular_plan_inert" seed (Checks.circularInert c.roots c.cs g i [])
      r := r.check "circular_plan_inert" seed (Checks.circularInert c.roots c.cs g i extra.requires)
  r := r.check "work_list" seed (Checks.workList planned.roots planned.cs)
  let ranked := rank planned.roots planned.cs pg
  let plain := rank planned.roots planned.cs {}
  r := r.count "rank: a number comes from a plan" (plain.any (·.via.isSome))
  r := r.count "rank: an entry is not priced (it has a plan that leads somewhere)" (plain.any (·.direct.isNone))
  r := r.count "rank: estimates or claims change the order" (ranked.map (·.iface) != plain.map (·.iface))
  let circled := (ifacesIn planned.roots planned.cs).filter fun i => isOpen (facts planned.cs) i &&
    !(livePlans planned.cs (facts planned.cs) i).isEmpty && (leavesOf planned.roots planned.cs {}).contains i
  r := r.count "rank: an interface whose plans all go in a circle" !circled.isEmpty
  r := r.count "rank: an interface that waits for a circle and is no leaf"
    ((ifacesIn planned.roots planned.cs).any fun i => isOpen (facts planned.cs) i && !circled.contains i &&
      (livePlans planned.cs (facts planned.cs) i).any fun k => k.requires.any circled.contains)
  let q := doubtful planned.roots planned.cs pg
  let q0 := doubtful planned.roots planned.cs {}
  r := r.count "doubt: a number is less than refuting directly (it comes through a step)"
    (q.any fun e => match e.number with | some k => k < doubtDirect pg e.iface | none => false)
  r := r.count "doubt: an entry says to look at something that follows from it" (q.any fun e => e.target != e.iface)
  r := r.count "doubt: the way to refute an entry is to solve something" (q.any fun e =>
    e.target == e.iface && match e.number with | some k => k < doubtDirect pg e.iface | none => false)
  r := r.count "doubt: a refutation would spare work" (q0.any fun e => e.damage > 0)
  r := r.count "doubt: what is recorded changes the order for refuters" (q.map (·.iface) != q0.map (·.iface))
  r := r.count "doubt: what is recorded changes the order of the work list"
    ((rank planned.roots planned.cs pg).map (·.iface) !=
      (rank planned.roots planned.cs { pg with doubts := [], dropped := [], looks := [] }).map (·.iface))
  r := r.count "rank: a plan with more than one open requirement"
    (plain.any fun e => match e.number with | some k => k > 1 | none => false)
  for k in c.cs do
    r := r.check "excise_closed" seed (Checks.exciseClosed c.cs k.id)
    r := r.count "excise: cascade" ((exciseSet c.cs k.id).length > 1)
  -- A tree for these contributions, and some of its files that did not build.
  let files := ["rave.toml", "Spec/A.lean", "Link/R1.lean", "verified/R1.json"] ++
    c.cs.flatMap fun k => [s!"Contrib/P{k.id}.lean", s!"Lib/P{k.id}/Aux.lean", s!"verified/P{k.id}.json"]
  for k in c.cs do
    let missing := ["Spec/A.lean", if k.id % 2 == 0 then s!"Contrib/P{k.id}.lean" else s!"Lib/P{k.id}/Aux.lean"]
    r := r.check "remove_whole" seed (Checks.removeWhole files missing)
    r := r.count "remove: a pull request that does not build goes whole"
      ((removePaths files (prsOf missing)).length == 5)
  return r

def prRound (seed : Nat) (r : Report) : Report := Id.run do
  let ((a, b, clash), _) := (do
      let a ← genPR 7
      let a ← if ← oneIn 2 then mutate a else pure a
      let b ← genPR 8
      let b ← if ← oneIn 3 then mutate b else pure b
      -- Control: a second PR that claims the first one's number.
      let clash ← genPR 7
      return (a, b, clash)).run seed
  let mut r := r
  for inp in [a, b] do
    r := r.check "accept_additive" seed (Checks.acceptAdditive inp)
    r := r.check "accept_known" seed (Checks.acceptKnown inp)
    r := r.check "accept_namespace" seed (Checks.acceptNamespace inp)
    r := r.check "accept_clean" seed (Checks.acceptClean inp)
    r := match gate inp with
      | .accept x =>
        (r.count s!"accept {x.kind.toString}").count "accept: a module with a compiler copy"
          (inp.probes.any fun p => p.decls.any (·.isUnsafe))
      | .refuse x => r.count s!"refuse {x.code.toString}"
      | .needBuild _ => r.count "need_build"
  r := r.check "independence" seed (Checks.independent a b)
  r := r.count "independence: both accepted"
    (match gate a, gate b with | .accept _, .accept _ => true | _, _ => false)
  let merged := { clash with baseFiles := clash.baseFiles ++ a.changes.map (·.path) }
  r := r.count "control: same number, second PR refused after the first merges"
    (match gate a, gate clash, gate merged with
     | .accept _, .accept _, .refuse _ => true
     | _, _, _ => false)
  return r

def run (seed n : Nat) : Report := Id.run do
  let mut r : Report := {}
  for k in [0:n] do
    r := caseRound (seed + 2 * k + 1) r
    r := prRound (seed + 2 * k + 2) r
  return r

end Rave.Fuzz
