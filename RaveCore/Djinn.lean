import RaveCore.Gate

/-!
# The Djinn backend's gate

A project whose `backend` is `djinn` does not use the Lean file rules.
Interfaces are Djinn declarations. Contributions are Rust, with proofs for
fills and for composition. The shell observes; this module decides.

A plan may be accepted with `composition = pending` after cheap early
checks. It does not solve its interface until a later composition
contribution, whose judgment is proved, is merged.
-/

namespace Rave.Djinn

open Rave

/-- What a Djinn path may be. -/
inductive Target where
  | iface (n : Nat) (name : String)
  | contrib (n : Nat) (rest : String)
  deriving Repr, BEq

def Target.number : Target → Nat
  | .iface n _ | .contrib n _ => n

def ifaceId (n : Nat) (name : String) : Iface :=
  s!"Iface.P{n}.{name}"

def stripSuffix (suf : List Char) (cs : List Char) : Option (List Char) :=
  if cs.length ≥ suf.length && cs.drop (cs.length - suf.length) == suf then
    some (cs.take (cs.length - suf.length))
  else none

def rsName (file : List Char) : Option String :=
  match stripSuffix ".rs".toList file with
  | some name => if validName name then some (String.ofList name) else none
  | none => none

/-- `Spec/Name.rs` or `Iface/P<n>/Name.rs` names an interface. -/
def ifaceOfPath (path : String) : Option Iface :=
  match splitOn '/' path.toList with
  | [dir, file] =>
    match rsName file with
    | some name =>
      if dir == "Spec".toList then some s!"Spec.{name}" else none
    | none => none
  | [dir, pr, file] =>
    match parsePR pr, rsName file with
    | some n, some name =>
      if dir == "Iface".toList then some (ifaceId n name) else none
    | _, _ => none
  | _ => none

def ifacesOf (files : List String) : List Iface :=
  files.filterMap ifaceOfPath

def parseTarget (path : String) : Option Target :=
  match splitOn '/' path.toList with
  | [dir, pr, file] =>
    match parsePR pr with
    | none => none
    | some n =>
      if dir == "Iface".toList then
        match rsName file with
        | some name => some (.iface n name)
        | none => none
      else if dir == "Contrib".toList && !file.isEmpty then
        some (.contrib n (String.ofList file))
      else none
  | dir :: pr :: rest =>
    match parsePR pr with
    | some n =>
      if dir == "Contrib".toList && !rest.isEmpty && rest.all (fun p => !p.isEmpty) then
        some (.contrib n (String.intercalate "/" (rest.map String.ofList)))
      else none
    | none => none
  | _ => none

/-- The kind of a Djinn contribution, as the claim names it. -/
inductive ClaimKind where
  | fill | plan | composition | retire
  deriving Repr, BEq, DecidableEq

def ClaimKind.parse : String → Option ClaimKind
  | "fill" => some .fill
  | "plan" => some .plan
  | "composition" => some .composition
  | "retire" => some .retire
  | _ => none

/-- What the shell observed about one Djinn pull request, after the cheap
or full checks the kind asks for. -/
structure Observation where
  /-- The claim file was found and parsed. -/
  claimOk : Bool
  kind : String
  provides : Iface
  requires : List Iface
  /-- Interface files of this PR declare a Djinn `fn` of that name. -/
  ifaceOk : Bool
  /-- Plan: `cargo check` of the plan against stubs of the children. -/
  checkOk : Bool
  /-- Fill or composition: `cargo djinn verify` (or the Verus backend)
  succeeded. The shell re-runs it; a contributor's `report.toml` is not
  an observation. -/
  verifyOk : Bool
  /-- The shell refused to treat `report.toml` as evidence. Always true
  when the shell followed the protocol. -/
  reportIgnored : Bool
  /-- A composition names the plan and the fills it was verified with.
  Excising one of those removes the composition too. -/
  imports : List Nat := []
  /-- A retirement names the pending plan it withdraws. -/
  retires : Nat := 0
  deriving Repr, BEq

structure GateInput where
  pr : Nat
  changes : List Change
  baseFiles : List String
  roots : List Iface
  mergeable : Bool := true
  /-- Absent until the shell has run the checks. -/
  built : Option Bool
  observation : Option Observation
  deriving Repr, BEq

inductive Decision where
  | refuse (r : Refusal)
  | needBuild
  | accept (a : Accepted)
  deriving Repr, BEq

def checkChange (inp : GateInput) (ch : Change) : Except Refusal Target := do
  if ch.status != "A" then throw ⟨.notAdded, ch.path⟩
  if ch.mode != "100644" then throw ⟨.fileMode, ch.path⟩
  let some t := parseTarget ch.path | throw ⟨.pathNotAllowed, ch.path⟩
  if t.number != inp.pr then throw ⟨.wrongNumber, ch.path⟩
  if inp.baseFiles.contains ch.path then throw ⟨.alreadyExists, ch.path⟩
  return t

def isIface : Target → Bool | .iface .. => true | _ => false
def isContrib : Target → Bool | .contrib .. => true | _ => false

def scope (inp : GateInput) : Except Refusal (Kind × List Target) := do
  if !inp.mergeable then throw ⟨.notMergeable, ""⟩
  if inp.changes.isEmpty then throw ⟨.emptyPR, ""⟩
  let ts ← inp.changes.mapM (checkChange inp)
  if ts.any isContrib then return (.contribution, ts)
  else if ts.any isIface then return (.interface, ts)
  else throw ⟨.pathNotAllowed, ""⟩

def known (inp : GateInput) (newIfaces : List Iface) : List Iface :=
  addNew (addNew inp.roots (ifacesOf inp.baseFiles)) newIfaces

def newIfaceIds (ts : List Target) : List Iface :=
  ts.filterMap fun
    | .iface n name => some (ifaceId n name)
    | .contrib .. => none

def decideClaim (inp : GateInput) (obs : Observation) (newIfaces : List Iface) :
    Except Refusal Contribution := do
  if !obs.claimOk then throw ⟨.badClaim, "claim.toml is missing or unreadable"⟩
  if !obs.reportIgnored then throw ⟨.untrustedReport, "the gate does not take report.toml as evidence"⟩
  if !obs.ifaceOk then throw ⟨.ifaceShape, "an interface file is not a Djinn declaration"⟩
  let some kind := ClaimKind.parse obs.kind | throw ⟨.badClaim, s!"unknown kind {obs.kind}"⟩
  let known := known inp newIfaces
  if !known.contains obs.provides then throw ⟨.unknownInterface, obs.provides⟩
  if obs.requires.contains bottom then throw ⟨.requiresBottom, ""⟩
  for r in obs.requires do
    if !known.contains r then throw ⟨.unknownInterface, r⟩
  match kind with
  | .fill =>
    if !obs.requires.isEmpty then throw ⟨.badClaim, "a fill requires nothing"⟩
    if !obs.verifyOk then throw ⟨.buildFailed, "cargo djinn verify did not succeed"⟩
    return { id := inp.pr, provides := obs.provides, requires := [], imports := [],
             verified := false, composition := .proved }
  | .plan =>
    if obs.requires.isEmpty then throw ⟨.badClaim, "a plan requires at least one interface"⟩
    if !obs.checkOk then throw ⟨.buildFailed, "the plan did not type-check against stubs of its children"⟩
    return { id := inp.pr, provides := obs.provides, requires := obs.requires, imports := [],
             verified := false, composition := .pending }
  | .composition =>
    if obs.requires.isEmpty then throw ⟨.badClaim, "a composition names the plan's children"⟩
    if !obs.verifyOk then throw ⟨.buildFailed, "the assembled crate did not verify"⟩
    return { id := inp.pr, provides := obs.provides, requires := obs.requires, imports := obs.imports,
             verified := false, composition := .proved }
  | .retire =>
    if obs.retires == 0 then throw ⟨.badClaim, "a retirement names the plan it withdraws"⟩
    if !obs.checkOk then throw ⟨.badClaim, "only the plan's author may retire a pending plan"⟩
    return { id := inp.pr, provides := obs.provides, requires := [], imports := [obs.retires],
             verified := false, composition := .retired }

def gate (inp : GateInput) : Decision :=
  match scope inp with
  | .error r => .refuse r
  | .ok (kind, ts) =>
    match inp.built with
    | none => .needBuild
    | some false => .refuse ⟨.buildFailed, ""⟩
    | some true =>
      match kind with
      | .interface =>
        match inp.observation with
        | none => .refuse ⟨.probeMissing, "no observation"⟩
        | some obs =>
          if !obs.ifaceOk then .refuse ⟨.ifaceShape, "an interface file is not a Djinn declaration"⟩
          else .accept { kind := .interface, ifaces := newIfaceIds ts, manifest := none }
      | .contribution =>
        match inp.observation with
        | none => .refuse ⟨.probeMissing, "no observation"⟩
        | some obs =>
          match decideClaim inp obs (newIfaceIds ts) with
          | .error r => .refuse r
          | .ok m =>
            .accept { kind := .contribution, ifaces := newIfaceIds ts, manifest := some m }
      | .library => .refuse ⟨.mixedKind, "the Djinn backend has no library files"⟩

/-- Manifests of Djinn contributions on main, from the claim files the
shell read and re-checked. A fill or composition on main is taken as
already verified at merge; status does not re-run the prover. -/
def manifestsOf (roots : List Iface) (files : List String)
    (claims : List (Nat × Observation)) : List Contribution × List Refusal :=
  let known := addNew roots (ifacesOf files)
  let (ok, bad) := claims.foldl (init := ([], [])) fun (ok, bad) (id, obs) =>
    let inp : GateInput :=
      { pr := id, changes := [], baseFiles := files, roots, built := some true,
        observation := some obs }
    match decideClaim inp obs [] with
    | .ok c =>
      if c.requires.all known.contains && known.contains c.provides then
        (ok ++ [{ c with verified := files.contains s!"verified/P{id}.json" }], bad)
      else (ok, bad ++ [⟨.unknownInterface, s!"P{id}"⟩])
    | .error r => (ok, bad ++ [{ r with detail := s!"P{id}: {r.detail}" }])
  let retired := (ok.filter (·.composition == .retired)).flatMap (·.imports)
  let ok := ok.map fun c =>
    if c.composition == .pending && retired.contains c.id then { c with composition := .retired } else c
  (ok, bad)

/-- Paths an excision of these pull requests removes on a Djinn project. -/
def excisePaths (files : List String) (ids : List Nat) : List String :=
  files.filter fun f =>
    hasPrefix "Link/" f || hasPrefix "verified/" f ||
    ids.any fun id =>
      hasPrefix s!"Contrib/P{id}/" f || hasPrefix s!"Iface/P{id}/" f

end Rave.Djinn
