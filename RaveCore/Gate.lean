import RaveCore.Model

/-!
# The gate's decision

Pure: it is told what was observed about a pull request and answers accept,
refuse, or "build these modules and ask again". Gathering the observations is
the shell's work. Everything here that a decision depends on is a structured
value; `detail` strings are for people.
-/

namespace Rave

/-! ## What the gate is told -/

/-- One changed path, as Git reports it between the base and the merged tree. -/
structure Change where
  path : String
  /-- Git's status letter: `A` added, `M` modified, `D` deleted, `T` type
  changed, … -/
  status : String
  /-- Git's mode of the new entry: `100644` regular file, `100755`
  executable, `120000` symlink, `160000` submodule. -/
  mode : String
  deriving Repr, BEq

/-- One binder domain, or the result, of a constant's type: a bare constant
without universe arguments, or anything else. -/
structure Atom where
  const : Option String
  deriving Repr, BEq

/-- A constant's type, read syntactically. -/
structure ConstFacts where
  kind : String
  levelParams : Nat
  isSort : Bool
  domains : List Atom
  result : Atom
  dependent : Bool
  deriving Repr, BEq

structure Decl where
  name : String
  kind : String
  isUnsafe : Bool
  isPrivate : Bool
  /-- For an unsafe `f._unsafe_rec`: the kernel confirmed that `f` satisfies
  its defining equation. -/
  twinOk : Bool := false
  deriving Repr, BEq

/-- What `rave-probe` reports about one compiled module. -/
structure Probe where
  module : String
  found : Bool
  /-- The file is in Lean's module system. Code is generated from such files
  alone (§6.6). -/
  isModule : Bool := true
  imports : List String
  /-- The kernel accepted the module's declarations on top of its imports. -/
  replayOk : Bool
  decls : List Decl
  /-- Environment extensions the module adds entries to. -/
  extensions : List String
  /-- Axioms reachable from any of the module's declarations. -/
  axioms : List String
  /-- The constant named like the module. -/
  self : Option ConstFacts
  /-- The constant `<module>.term`. -/
  term : Option ConstFacts
  deriving Repr, BEq

structure Config where
  /-- The axiom whitelist. -/
  axioms : List String
  /-- Environment extensions a module may add entries to. -/
  extensions : List String
  /-- First components of modules outside the project that may be imported. -/
  importRoots : List String
  /-- Accept `I₁ → … → Iₙ → False` with n ≥ 2. -/
  setRefutations : Bool
  deriving Repr, BEq

structure GateInput where
  /-- The pull request number. -/
  pr : Nat
  changes : List Change
  /-- Every path in the base tree. -/
  baseFiles : List String
  roots : List Iface
  config : Config
  /-- Absent until the shell has built the modules the gate asked for. -/
  buildOk : Option Bool
  /-- The PR merges into main without conflict. -/
  mergeable : Bool := true
  /-- Compiled files of modules already on main that the PR's build changed. -/
  tampered : List String := []
  probes : List Probe
  deriving Repr, BEq

/-! ## Paths -/

/-- What a path may be. Anything else is not for the bot to merge. -/
inductive Target where
  | iface (n : Nat) (name : String)
  | contrib (n : Nat)
  | lib (n : Nat) (name : String)
  deriving Repr, BEq

def Target.number : Target → Nat
  | .iface n _ | .contrib n | .lib n _ => n

def Target.module : Target → String
  | .iface n name => s!"Iface.P{n}.{name}"
  | .contrib n => s!"Contrib.P{n}"
  | .lib n name => s!"Lib.P{n}.{name}"

def splitOn (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    match splitOn sep cs with
    | [] => [[c]]
    | hd :: tl => if c == sep then [] :: hd :: tl else (c :: hd) :: tl

def digitsToNat (ds : List Char) : Nat :=
  ds.foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0

/-- `P<n>`, n in canonical decimal, n ≥ 1. One spelling per number. -/
def parsePR : List Char → Option Nat
  | 'P' :: d :: ds =>
    if d != '0' && (d :: ds).all Char.isDigit then some (digitsToNat (d :: ds)) else none
  | _ => none

/-- An ASCII identifier: a letter, then letters, digits and underscores. -/
def validName : List Char → Bool
  | [] => false
  | c :: cs => c.isAlpha && cs.all fun d => d.isAlphanum || d == '_'

def dotLean : List Char := ".lean".toList

/-- `<stem>.lean` gives `<stem>`. -/
def stripDotLean (cs : List Char) : Option (List Char) :=
  if cs.length ≥ dotLean.length && cs.drop (cs.length - dotLean.length) == dotLean then
    some (cs.take (cs.length - dotLean.length))
  else none

def parseTarget (path : String) : Option Target :=
  match splitOn '/' path.toList with
  | [dir, pr, file] =>
    match parsePR pr, stripDotLean file with
    | some n, some name =>
      if !validName name then none
      else if dir == "Iface".toList then some (.iface n (String.ofList name))
      else if dir == "Lib".toList then some (.lib n (String.ofList name))
      else none
    | _, _ => none
  | [dir, file] =>
    match stripDotLean file with
    | some stem =>
      match parsePR stem with
      | some n => if dir == "Contrib".toList then some (.contrib n) else none
      | none => none
    | none => none
  | _ => none

/-- The interfaces that exist in a tree, read off its paths. -/
def ifacesOf (files : List String) : List Iface :=
  files.filterMap fun f =>
    match parseTarget f with
    | some (.iface n name) => some (Target.module (.iface n name))
    | _ => none

/-! ## Decisions -/

inductive Code where
  -- scope
  | notMergeable | emptyPR | notAdded | fileMode | pathNotAllowed | wrongNumber | alreadyExists | mixedKind
  -- content
  | buildFailed | buildTampered | strongRejected | probeMissing | probeAmbiguous | notModule | kernelReplay | declaration
  | namespace_ | extension
  | axioms | importNotAllowed | ifaceShape | termShape | unknownInterface | requiresBottom
  | setRefutation | badClaim | untrustedReport
  deriving Repr, BEq, DecidableEq

def Code.toString : Code → String
  | .notMergeable => "not_mergeable" | .emptyPR => "empty_pr" | .notAdded => "not_added" | .fileMode => "file_mode"
  | .pathNotAllowed => "path_not_allowed" | .wrongNumber => "wrong_number"
  | .alreadyExists => "already_exists" | .mixedKind => "mixed_kind"
  | .buildFailed => "build_failed" | .buildTampered => "build_tampered"
  | .strongRejected => "strong_rejected" | .probeMissing => "probe_missing"
  | .probeAmbiguous => "probe_ambiguous" | .notModule => "not_module"
  | .kernelReplay => "kernel_replay" | .declaration => "declaration"
  | .namespace_ => "namespace" | .extension => "extension" | .axioms => "axioms"
  | .importNotAllowed => "import_not_allowed" | .ifaceShape => "iface_shape"
  | .termShape => "term_shape" | .unknownInterface => "unknown_interface"
  | .requiresBottom => "requires_bottom" | .setRefutation => "set_refutation"
  | .badClaim => "bad_claim" | .untrustedReport => "untrusted_report"

inductive Kind where
  | interface | contribution | library
  deriving Repr, BEq, DecidableEq

def Kind.toString : Kind → String
  | .interface => "interface" | .contribution => "contribution" | .library => "library"

structure Refusal where
  code : Code
  detail : String
  deriving Repr, BEq

structure Accepted where
  kind : Kind
  /-- Interfaces the PR introduces. -/
  ifaces : List Iface
  /-- The contribution, when the PR carries one. `verified` is false: the
  compile tier does not grant it. -/
  manifest : Option Contribution
  deriving Repr, BEq

inductive Decision where
  | refuse (r : Refusal)
  | needBuild (modules : List String)
  | accept (a : Accepted)
  deriving Repr, BEq

/-! ## Scope: decided before anything of the PR is compiled -/

def checkChange (inp : GateInput) (ch : Change) : Except Refusal Target := do
  if ch.status != "A" then throw ⟨.notAdded, ch.path⟩
  if ch.mode != "100644" then throw ⟨.fileMode, ch.path⟩
  let some t := parseTarget ch.path | throw ⟨.pathNotAllowed, ch.path⟩
  if t.number != inp.pr then throw ⟨.wrongNumber, ch.path⟩
  if inp.baseFiles.contains ch.path then throw ⟨.alreadyExists, ch.path⟩
  return t

def isIface : Target → Bool | .iface .. => true | _ => false
def isContrib : Target → Bool | .contrib .. => true | _ => false
def isLib : Target → Bool | .lib .. => true | _ => false

def scope (inp : GateInput) : Except Refusal (Kind × List Target) := do
  if inp.changes.isEmpty then throw ⟨.emptyPR, ""⟩
  let ts ← inp.changes.mapM (checkChange inp)
  if ts.any isLib then
    if ts.all isLib then return (.library, ts) else throw ⟨.mixedKind, "library files with others"⟩
  else if ts.any isContrib then return (.contribution, ts)
  else return (.interface, ts)

/-! ## Content: decided on the probe of each new module -/

def hasPrefix (pre s : String) : Bool :=
  s.toList.take pre.length == pre.toList

/-- `name` is `mod` or below it. -/
def inNamespace (mod name : String) : Bool :=
  name == mod || hasPrefix (mod ++ ".") name

def rootOf (module : String) : String :=
  String.ofList ((splitOn '.' module.toList).headD [])

/-- A `Contrib.P<k>` module names contribution `k`. -/
def contribIdOf (module : String) : Option Nat :=
  match splitOn '.' module.toList with
  | [c, p] => if c == "Contrib".toList then parsePR p else none
  | _ => none

def importAllowed (cfg : Config) (t : Target) (imp : String) : Bool :=
  let r := rootOf imp
  if r == "Spec" || r == "Iface" || r == "Lib" then true
  else if r == "Contrib" then isContrib t && (contribIdOf imp).isSome
  else cfg.importRoots.contains r

def unsafeRec : String := "._unsafe_rec"
def ctorIdxImpl : String := ".ctorIdx._impl"

/-- `name` is `stem ++ suffix`; the stem. -/
def stemOf (suffix name : String) : Option String :=
  let n := name.toList
  let k := n.length - suffix.length
  if n.length > suffix.length && n.drop k == suffix.toList then some (String.ofList (n.take k)) else none

/-- The two unsafe declarations Lean's compiler makes for itself, which the
probe confirms against the declaration they stand for. `f._unsafe_rec`, for
a safe definition `f` of the same module: the copy made of every recursive
function, confirmed by having the kernel check that `f` satisfies the copy's
equation. `T.ctorIdx._impl`, for an inductive type `T` of the same module:
confirmed to read the constructor's index off the object. Nothing else
unsafe is accepted. -/
def compilerTwin (p : Probe) (d : Decl) : Bool :=
  d.twinOk && d.kind == "def" &&
    ((match stemOf unsafeRec d.name with
      | some f => p.decls.any fun g => g.name == f && g.kind == "def" && !g.isUnsafe
      | none => false) ||
     (match stemOf ctorIdxImpl d.name with
      | some t => p.decls.any fun g => g.name == t && g.kind == "inductive" && !g.isUnsafe
      | none => false))

/-- The rules of §4.5 on one compiled module. -/
def fileRules (cfg : Config) (mod : String) (importOk : String → Bool) (p : Probe) :
    Except Refusal Unit := do
  if !p.found then throw ⟨.probeMissing, mod⟩
  if !p.isModule then throw ⟨.notModule, mod⟩
  if !p.replayOk then throw ⟨.kernelReplay, mod⟩
  for d in p.decls do
    if d.kind == "axiom" || d.kind == "opaque" || d.kind == "quot" then
      throw ⟨.declaration, s!"{d.name}: {d.kind}"⟩
    if d.isUnsafe && !compilerTwin p d then throw ⟨.declaration, s!"{d.name}: unsafe"⟩
    if d.isPrivate then
      if !hasPrefix s!"_private.{mod}.0." d.name then throw ⟨.namespace_, d.name⟩
    else if !inNamespace mod d.name then throw ⟨.namespace_, d.name⟩
  for e in p.extensions do
    if !cfg.extensions.contains e then throw ⟨.extension, e⟩
  for a in p.axioms do
    if !cfg.axioms.contains a then throw ⟨.axioms, a⟩
  for i in p.imports do
    if !importOk i then throw ⟨.importNotAllowed, i⟩

/-- The one probe of a module. Two answers for one module are no answer:
the decision would depend on which is read. -/
def probeOf (probes : List Probe) (mod : String) : Except Refusal Probe :=
  match probes.filter (·.module == mod) with
  | [p] => pure p
  | [] => throw ⟨.probeMissing, mod⟩
  | _ => throw ⟨.probeAmbiguous, mod⟩

def checkModule (inp : GateInput) (t : Target) : Except Refusal Probe := do
  let mod := t.module
  let p ← probeOf inp.probes mod
  fileRules inp.config mod (importAllowed inp.config t) p
  return p

def checkIface (p : Probe) : Except Refusal Unit := do
  let some c := p.self | throw ⟨.ifaceShape, s!"{p.module}: no constant of that name"⟩
  if c.kind != "def" && c.kind != "inductive" then throw ⟨.ifaceShape, s!"{p.module}: {c.kind}"⟩
  if c.levelParams != 0 then throw ⟨.ifaceShape, s!"{p.module}: universe parameters"⟩
  if !c.isSort then throw ⟨.ifaceShape, s!"{p.module}: not a type"⟩

/-- Read `requires` and `provides` off the type of `term`. -/
def manifestOf (pr : Nat) (known : List Iface) (cfg : Config) (p : Probe) :
    Except Refusal Contribution := do
  let some c := p.term | throw ⟨.termShape, s!"{p.module}.term is missing"⟩
  if c.kind != "def" && c.kind != "theorem" then throw ⟨.termShape, s!"term is a {c.kind}"⟩
  if c.levelParams != 0 then throw ⟨.termShape, "universe parameters"⟩
  if c.dependent then throw ⟨.termShape, "a requirement is mentioned later in the type"⟩
  let some provides := c.result.const | throw ⟨.termShape, "the result is not an interface name"⟩
  let requires ← c.domains.mapM fun a =>
    match a.const with
    | some n => pure n
    | none => throw (⟨.termShape, "a requirement is not an interface name"⟩ : Refusal)
  if requires.contains bottom then throw ⟨.requiresBottom, ""⟩
  for r in requires do
    if !known.contains r then throw ⟨.unknownInterface, r⟩
  if provides != bottom && !known.contains provides then throw ⟨.unknownInterface, provides⟩
  if provides == bottom && requires.length ≥ 2 && !cfg.setRefutations then
    throw ⟨.setRefutation, ""⟩
  return { id := pr, provides, requires, imports := p.imports.filterMap contribIdOf,
           verified := false }

def content (inp : GateInput) (kind : Kind) (ts : List Target) : Except Refusal Accepted := do
  let newIfaces := (ts.filter isIface).map Target.module
  let known := addNew (addNew inp.roots (ifacesOf inp.baseFiles)) newIfaces
  let mut manifest := none
  for t in ts do
    let p ← checkModule inp t
    match t with
    | .iface .. => checkIface p
    | .contrib .. => manifest := some (← manifestOf inp.pr known inp.config p)
    | .lib .. => pure ()
  return { kind, ifaces := newIfaces, manifest }

/-! ## Reading main back -/

/-- The manifests of the contributions on main, read off their probes. Each
was accepted by the gate when it merged; this recomputes what the gate
derived then, so that status needs nothing but the tree. A contribution is
`verified` when the tree holds a record for it. -/
def manifestsOf (roots : List Iface) (files : List String) (cfg : Config) (probes : List Probe) :
    List Contribution × List Refusal :=
  let known := addNew roots (ifacesOf files)
  probes.foldl (init := ([], [])) fun (ok, bad) p =>
    match contribIdOf p.module with
    | none => (ok, bad)
    | some id =>
      match manifestOf id known cfg p with
      | .ok c => (ok ++ [{ c with verified := files.contains s!"verified/P{id}.json" }], bad)
      | .error r => (ok, bad ++ [{ r with detail := s!"{p.module}: {r.detail}" }])

/-- What an excision removes from the tree: the contributions' files, their
verification records, and every link file (links are derived; link again). -/
def excisePaths (files : List String) (ids : List Nat) : List String :=
  files.filter fun f =>
    hasPrefix "Link/" f || hasPrefix "verified/R" f || ids.any fun id => f == s!"Contrib/P{id}.lean" || f == s!"verified/P{id}.json"

/-- The pull request a contributed file came with. -/
def prOf (path : String) : Option Nat :=
  (parseTarget path).map Target.number

/-- The pull requests that some file among `paths` came with. -/
def prsOf (paths : List String) : List Nat :=
  (paths.filterMap prOf).eraseDups

/-- What goes when pull requests are removed whole: every file they added,
of whatever kind, their records, and every link file. This is the removal
for contributions that do not build: nothing can be read off them, so
nothing of theirs is kept. What imported them does not build either, and is
removed the same way. -/
def removePaths (files : List String) (ids : List Nat) : List String :=
  files.filter fun f =>
    hasPrefix "Link/" f || hasPrefix "verified/R" f ||
    (match prOf f with | some n => ids.contains n | none => false) ||
    ids.any fun id => f == s!"verified/P{id}.json"

/-! ## The link file -/

def moduleTarget (module : String) : Option Target :=
  parseTarget (String.ofList (module.toList.map fun c => if c == '.' then '/' else c) ++ ".lean")

def contributedRoots : List String := ["Iface", "Lib", "Contrib"]

/-- What a file the bot writes under `Link/` may import. -/
def linkImportAllowed (cfg : Config) (imp : String) : Bool :=
  let r := rootOf imp
  r == "Spec" || r == "Contrib" || r == "Link" || cfg.importRoots.contains r

/-- The link, checked on one fresh build of everything it imports. Every
project module it reaches through imports is there. Every one of them that
was contributed, and every file under `Link/`, meets the file rules again on
this build: the gate applied them to another build, and it is this build's
compiled modules that the checks below and code generation read. The
specification's modules are not judged here; the shell reports separately
that the rest of the build left them as they were (§5.5). Then the link's
`term` has the root as its type. -/
def checkLink (cfg : Config) (root : Iface) (module : String) (probes : List Probe) :
    Except Refusal Unit := do
  for p in probes do
    let _ ← probeOf probes p.module
    if !p.found then throw ⟨.probeMissing, p.module⟩
    if !p.replayOk then throw ⟨.kernelReplay, p.module⟩
    let r := rootOf p.module
    if contributedRoots.contains r then
      let some t := moduleTarget p.module | throw ⟨.pathNotAllowed, p.module⟩
      fileRules cfg p.module (importAllowed cfg t) p
    else if r == "Link" then
      fileRules cfg p.module (linkImportAllowed cfg) p
    for i in p.imports do
      let r := rootOf i
      if (r == "Spec" || r == "Link" || contributedRoots.contains r) &&
          !probes.any (·.module == i) then throw ⟨.probeMissing, i⟩
  let p ← probeOf probes module
  let some c := p.term | throw ⟨.termShape, s!"{module}.term is missing"⟩
  if c.kind != "def" && c.kind != "theorem" then throw ⟨.termShape, s!"term is a {c.kind}"⟩
  if !c.domains.isEmpty then throw ⟨.termShape, "the link still requires something"⟩
  if c.result.const != some root then throw ⟨.termShape, s!"the link's type is not {root}"⟩
  for a in p.axioms do
    if !cfg.axioms.contains a then throw ⟨.axioms, a⟩

/-- The modules of the specification, from the files on main. -/
def specModules (files : List String) : List String :=
  files.filterMap fun f =>
    if hasPrefix "Spec/" f then
      (stripDotLean f.toList).map fun cs => String.ofList (cs.map fun c => if c == '/' then '.' else c)
    else none

/-- The specification modules a link's challenge imports: those on main that
the link reaches, in the order main lists them. A project may hold roots
whose specifications are independent, and do not load together; a link is
judged against the specification it is built on, and no other. Whatever
`reached` holds, nothing contributed is among the result. -/
def challengeModules (files reached : List String) : List String :=
  (specModules files).filter fun m => reached.contains m

structure LinkVerdict where
  level : Level
  /-- Verification records to commit: one for the link, one for each
  contribution it uses. Empty at level `compiled`. -/
  records : List String
  deriving Repr

/-- The verdict on a link. `strong` is what the strong tier said about it,
if it ran. A link that passes the compile-tier check and fails the strong
tier is refused: that is a gate bug or an exploit of one, never a link. -/
def judgeLink (cfg : Config) (root : Iface) (rev : Nat) (module : String) (probes : List Probe)
    (strong : Option Bool) (uses : List Nat) : Except Refusal LinkVerdict := do
  checkLink cfg root module probes
  match strong with
  | none => return { level := .compiled, records := [] }
  | some false => throw ⟨.strongRejected, module⟩
  | some true =>
    return { level := .verified,
             records := s!"verified/R{rev}.json" :: (addNew [] uses).map fun id => s!"verified/P{id}.json" }

/-- The gate. -/
def gate (inp : GateInput) : Decision :=
  if !inp.mergeable then .refuse ⟨.notMergeable, ""⟩ else
  match scope inp with
  | .error r => .refuse r
  | .ok (kind, ts) =>
    match inp.buildOk with
    | none => .needBuild (ts.map Target.module)
    | some false => .refuse ⟨.buildFailed, ""⟩
    | some true =>
      if let some f := inp.tampered.head? then .refuse ⟨.buildTampered, f⟩ else
      match content inp kind ts with
      | .error r => .refuse r
      | .ok a => .accept a

end Rave
