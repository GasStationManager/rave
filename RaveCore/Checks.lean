import RaveCore.Statements

/-!
# The statements as executable checks

One `Bool` function per statement of `RaveCore.Statements`, deciding it on
one input. They are written apart from the definitions they check, and are
run over generated inputs by `RaveCore.Fuzz`.
-/

namespace Rave.Checks

/-- `solved_sound_stmt` and `no_false_alarm_stmt`, with the world given as the
list of interfaces that can be met. Vacuous unless every judgment is true in
it. -/
def trueIn (world : List Iface) (c : Contribution) : Bool :=
  !c.requires.all world.contains || world.contains c.provides

def soundIn (world : List Iface) (cs : List Contribution) : Bool :=
  !cs.all (trueIn world) ||
    ((witnesses cs).all (fun w => world.contains w.iface) &&
     (world.contains bottom || !(status [] cs).alarm))

def witnessGrounded (cs : List Contribution) : Bool :=
  let ws := witnesses cs
  ws.all fun x => cs.any fun c =>
    c.id == x.contrib && c.provides == x.iface &&
    c.requires.all fun r => ws.any fun y => y.iface == r && y.round < x.round

/-- One witness per interface. -/
def witnessUnique (cs : List Contribution) : Bool :=
  let is := (witnesses cs).map (·.iface)
  (addNew [] is).length == is.length

def witnessesClosed (cs : List Contribution) : Bool :=
  cs.all fun c => !ready (witnesses cs) c

def mergeMonotone (cs : List Contribution) (c : Contribution) : Bool :=
  (witnesses cs).all fun w => solved (cs ++ [c]) w.iface

def wellFormedLink (cs : List Contribution) (root : Iface) (bs : List Binding) : Bool :=
  (match bs.getLast? with | some b => b.iface == root | none => false) &&
  (List.range bs.length).all fun k =>
    match bs[k]? with
    | none => false
    | some b =>
      (cs.any fun c => c.id == b.contrib && c.provides == b.iface && c.requires == b.args) &&
      b.args.all fun a => (bs.take k).any (·.iface == a)

def defaultLinkExists (cs : List Contribution) : Bool :=
  (witnesses cs).all fun w => (defaultLink cs w.iface).isSome

def linkWellFormed (cs : List Contribution) (sel : Selection) (root : Iface) : Bool :=
  match link cs sel root with
  | some bs => wellFormedLink cs root bs
  | none => true

def workList (roots : List Iface) (cs : List Contribution) : Bool :=
  let st := status roots cs
  roots.all (fun r => solved cs r || refuted cs r || st.open_.contains r) &&
  st.open_.all (fun i => !solved cs i && !refuted cs i) &&
  -- everything listed is a root or is required by a live plan for something listed
  st.open_.all (fun i => roots.contains i ||
    cs.any fun c => c.requires.contains i && !dead (facts cs) c && c.provides != i && st.open_.contains c.provides) &&
  -- and everything such a plan requires that is still open is listed
  cs.all fun c => !(st.open_.contains c.provides && !dead (facts cs) c && !c.requires.contains c.provides) ||
    c.requires.all fun r => solved cs r || refuted cs r || st.open_.contains r

/-- `refuted_sound_stmt`, with the world as a list. Vacuous unless every
judgment is true in it and `⊥` is not. -/
def refutedSound (world : List Iface) (cs : List Contribution) (is : List Iface) : Bool :=
  !cs.all (trueIn world) || world.contains bottom ||
    is.all fun i => !(refuted cs i && world.contains i)

/-- `refuted_direct_stmt` and `refuted_back_stmt`, the latter for each
merged contribution and each interface it requires. -/
def refutedSteps (cs : List Contribution) : Bool :=
  cs.all fun c =>
    (!(c.provides == bottom && c.requires.length == 1) || c.requires.all (refuted cs)) &&
    (!refuted cs c.provides ||
      c.requires.all fun i => !(c.requires.all fun r => r == i || solved cs r) || refuted cs i)

/-- `refuted_needs_bottom_stmt`, `refutation_enough_stmt`,
`facts_refuted_stmt` and `status_refuted_stmt`, on these interfaces. -/
def refutedFacts (roots : List Iface) (cs : List Contribution) (is : List Iface) : Bool :=
  let f := facts cs
  let st := status roots cs
  st.refuted.all (fun i => (ifacesIn roots cs).contains i && refuted cs i) &&
  (bottom :: is ++ ifacesIn roots cs).all fun i =>
    f.isRefuted i == refuted cs i &&
    (!(refuted cs i && i != bottom) || cs.any (·.provides == bottom)) &&
    (!((ifacesIn roots cs).contains i && refuted cs i) || st.refuted.contains i) &&
    (if refuted cs i then
       let used := refutation cs i
       used.all (fun k => cs.any (·.id == k)) && refuted (cs.filter fun c => used.contains c.id) i &&
       (st.alarm || !st.refuted.contains i || st.refutations.lookup i == some used)
     else refutation cs i == [])

/-- `rank_same_list_stmt` and `rank_ordered_stmt`. -/
def rankList (roots : List Iface) (cs : List Contribution) (g : Guidance) : Bool :=
  let r := rank roots cs g
  let names := r.map (·.iface)
  let work := (status roots cs).open_
  names.length == work.length && work.all names.contains && (addNew [] names).length == names.length &&
  (List.range (r.length - 1)).all fun k =>
    match r[k]?, r[k + 1]? with
    | some a, some b => before a b
    | _, _ => false

/-- `numbers_of_open_stmt` and `numbers_fixpoint_stmt`. -/
def numbersSound (roots : List Iface) (cs : List Contribution) (g : Guidance) : Bool :=
  let n := numbers roots cs g
  (ifacesIn roots cs).all fun i =>
    (if solved cs i then numberOf n i == some 0
     else if refuted cs i then numberOf n i == none
     else match numberOf n i with | some k => 1 ≤ k | none => false) &&
    numberOf n i == numberAt cs (facts cs) g (leavesOf roots cs g) n i

/-- `doubt_of_open_stmt`, `doubt_fixpoint_stmt`, `doubt_evidence_stmt` and
`doubt_inert_stmt`. -/
def doubtSound (roots : List Iface) (cs : List Contribution) (g : Guidance) : Bool :=
  let d := doubtNumbers roots cs g
  let fewer := doubtNumbers roots cs { g with looks := [] }
  let more := doubtNumbers roots cs { g with dropped := [] }
  numbers roots cs g == numbers roots cs { g with doubts := [], dropped := [], looks := [] } &&
  (ifacesIn roots cs).all fun i =>
    (if refuted cs i then numberOf d i == some 0
     else if solved cs i then numberOf d i == none
     else match numberOf d i with | some k => 1 ≤ k && k ≤ doubtDirect g i | none => false) &&
    numberOf d i == doubtAt cs (facts cs) g (numbers roots cs g) d i &&
    Cost.le (numberOf fewer i) (numberOf d i) && Cost.le (numberOf d i) (numberOf more i)

/-- `doubtful_list_stmt` and `doubtful_target_stmt`. -/
def doubtfulList (roots : List Iface) (cs : List Contribution) (g : Guidance) : Bool :=
  let q := doubtful roots cs g
  let names := q.map (·.iface)
  let work := (status roots cs).open_
  let d := doubtNumbers roots cs g
  names.length == work.length && work.all names.contains && (addNew [] names).length == names.length &&
  ((List.range (q.length - 1)).all fun k =>
    match q[k]?, q[k + 1]? with
    | some a, some b => a.before b
    | _, _ => false) &&
  q.all fun e =>
    e.number == numberOf d e.iface &&
    (e.target == e.iface ||
      (!solved cs e.target && !refuted cs e.target &&
       numberOf d e.target == some (doubtDirect g e.target) && Cost.le (numberOf d e.target) e.number))

/-- `rank_scored_stmt`. -/
def rankScored (roots : List Iface) (cs : List Contribution) (g : Guidance) : Bool :=
  (rank roots cs g).all fun e => e.direct.isNone || e.score.isSome

/-- `claims_raise_stmt`. -/
def claimsRaise (roots : List Iface) (cs : List Contribution) (g : Guidance) : Bool :=
  let bare := numbers roots cs { g with claims := [] }
  let with_ := numbers roots cs g
  (ifacesIn roots cs).all fun i => Cost.le (numberOf bare i) (numberOf with_ i)

/-- `circular_plan_inert_stmt`, for a plan of `i` from itself and `also`,
under a number not in use. -/
def circularInert (roots : List Iface) (cs : List Contribution) (g : Guidance) (i : Iface)
    (also : List Iface) : Bool :=
  let c : Contribution := { id := cs.length + 1000, provides := i, requires := i :: also, imports := [], verified := false }
  i == bottom ||
    ((status roots (cs ++ [c])).open_ == (status roots cs).open_ &&
     (ifacesIn roots cs).all fun j =>
      numberOf (numbers roots (cs ++ [c]) g) j == numberOf (numbers roots cs g) j)

def removeWhole (files missing : List String) : Bool :=
  let ids := prsOf missing
  let gone := removePaths files ids
  files.all fun f =>
    match prOf f with
    | some n => gone.contains f == ids.contains n
    | none => !gone.contains f || hasPrefix "Link/" f || hasPrefix "verified/" f

def exciseClosed (cs : List Contribution) (id : Nat) : Bool :=
  let gone := exciseSet cs id
  gone.contains id &&
  (excise cs id).all (fun c => c.imports.all fun k => !gone.contains k) &&
  -- nothing is removed without cause
  cs.all fun c => !(gone.contains c.id && c.id != id) || c.imports.any gone.contains

def acceptAdditive (inp : GateInput) : Bool :=
  match gate inp with
  | .accept _ => inp.changes.all fun ch =>
      ch.status == "A" && ch.mode == "100644" && !inp.baseFiles.contains ch.path &&
      (match parseTarget ch.path with | some t => t.number == inp.pr | none => false)
  | _ => true

def acceptKnown (inp : GateInput) : Bool :=
  match gate inp with
  | .accept a =>
    match a.manifest with
    | none => true
    | some m =>
      let known := fun (i : Iface) =>
        inp.roots.contains i || (ifacesOf inp.baseFiles).contains i || a.ifaces.contains i
      m.id == inp.pr && m.requires.all known && (m.provides == bottom || known m.provides)
  | _ => true

def acceptNamespace (inp : GateInput) : Bool :=
  match gate inp with
  | .accept _ => inp.changes.all fun ch =>
      match parseTarget ch.path with
      | none => false
      | some t => inp.probes.all fun p => p.module != t.module ||
          p.decls.all fun d => d.isPrivate || inNamespace t.module d.name
  | _ => true

/-- `ConfirmedCopy`. Written from the statement, not from the gate's own
test for a copy. -/
def confirmedCopy (p : Probe) (d : Decl) : Bool :=
  d.twinOk && d.kind == "def" && p.decls.any fun g => !g.isUnsafe &&
    ((d.name == g.name ++ "._unsafe_rec" && g.kind == "def") ||
     (d.name == g.name ++ ".ctorIdx._impl" && g.kind == "inductive"))

/-- `CleanModule`. -/
def cleanModule (cfg : Config) (t : Target) (p : Probe) : Bool :=
  p.found && p.isModule && p.replayOk &&
  p.axioms.all cfg.axioms.contains &&
  p.extensions.all cfg.extensions.contains &&
  p.imports.all (importAllowed cfg t) &&
  p.decls.all fun d =>
    d.kind != "axiom" && d.kind != "opaque" && d.kind != "quot" &&
    (!d.isUnsafe || confirmedCopy p d) &&
    (!d.isPrivate || ("_private." ++ t.module ++ ".0.").isPrefixOf d.name)

/-- `accept_clean_stmt` and `accept_probed_once_stmt`. -/
def acceptClean (inp : GateInput) : Bool :=
  match gate inp with
  | .accept _ => inp.changes.all fun ch =>
      match parseTarget ch.path with
      | none => false
      | some t =>
        let answers := inp.probes.filter (·.module == t.module)
        answers.length == 1 && answers.all (cleanModule inp.config t)
  | _ => true

def independent (a b : GateInput) : Bool :=
  if a.pr == b.pr || a.baseFiles != b.baseFiles || a.roots != b.roots || a.config != b.config then true
  else match gate a, gate b with
    | .accept _, .accept rb =>
      gate { b with baseFiles := b.baseFiles ++ a.changes.map (·.path) } == .accept rb
    | _, _ => true

end Rave.Checks
