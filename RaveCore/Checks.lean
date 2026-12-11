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
    cs.any fun c => c.requires.contains i && !dead cs c && st.open_.contains c.provides) &&
  -- and everything such a plan requires that is still open is listed
  cs.all fun c => !(st.open_.contains c.provides && !dead cs c) ||
    c.requires.all fun r => solved cs r || refuted cs r || st.open_.contains r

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
