import Lean
import Lean.Replay

/-!
`rave-probe MODULE...` reports facts about compiled Lean modules as JSON, one
line per module. It reads `.olean` files; it never elaborates source text, so
nothing a module's author wrote runs here.

A file in Lean's module system compiles to three parts: what importers see,
what the editor sees, and everything. Importers see a theorem as an axiom and
an unexposed definition without its body, so the probe reads the last part:
that is where the declarations are as the kernel has to check them.

This program is trusted and is not part of the proved core. It decides
nothing: `rave-core` reads its output.
-/

open Lean Meta

namespace Rave.Probe

def unsafeRec : String := "_unsafe_rec"

/-- `f._unsafe_rec ↦ f`, everywhere in a term. -/
def untwin (e : Expr) : Expr :=
  e.replace fun
    | .const (.str g s) ls => if s == unsafeRec then some (.const g ls) else none
    | _ => none

/-- For every recursive function `f`, Lean keeps an unsafe copy
`f._unsafe_rec` whose body calls itself, and the compiler generates code from
the copy, not from `f`. A module can also declare such a constant by hand,
and then the compiled `f` is whatever the hand-written copy says.

This check asks the kernel whether `f` satisfies the copy's defining
equation: with the copy's body `B` and every `g._unsafe_rec` in it read as
`g`, the theorem `∀ xs, f xs = B xs` must be proved by the unfolding lemma
Lean derives for `f`. The statement goes through the kernel as a safe
theorem, so it can mention nothing unsafe. If it holds, code generated from
the copy computes `f` whenever it terminates. -/
def checkTwin (twin : Name) : MetaM Unit := do
  let .str f s := twin | throwError "not a compiler copy"
  unless s == unsafeRec do throwError "not a compiler copy"
  let env ← getEnv
  let some (.defnInfo tv) := env.find? twin | throwError "the copy is not a definition"
  let some (.defnInfo fv) := env.find? f | throwError "no definition {f}"
  unless fv.safety == .safe do throwError "{f} is not safe"
  let some eqn ← getUnfoldEqnFor? f (nonRec := false)
    | throwError "{f} is not recursive: Lean derives no unfolding lemma for it"
  let ei ← getConstInfo eqn
  let stmt ← forallTelescope ei.type fun xs body => do
    let some (_, lhs, _) := body.eq? | throwError "the unfolding lemma is not an equation"
    unless lhs.getAppFn.isConstOf f && lhs.getAppArgs == xs do
      throwError "unexpected unfolding lemma for {f}"
    unless tv.levelParams.length == lhs.getAppFn.constLevels!.length do
      throwError "universe parameters differ"
    let value := tv.value.instantiateLevelParams tv.levelParams lhs.getAppFn.constLevels!
    mkForallFVars xs (mkApp body.appFn! ((untwin value).beta xs))
  addDecl <| .thmDecl {
    name := twin ++ `rave_check, levelParams := ei.levelParams, type := stmt,
    value := mkConst eqn (ei.levelParams.map mkLevelParam) }

/-- Run `checkTwin` in the module's own environment. -/
def twinOk (env : Environment) (twin : Name) : IO (Option String) := do
  let ctx : Core.Context := { fileName := "<rave-probe>", fileMap := default }
  try
    let _ ← (checkTwin twin).run'.toIO ctx { env }
    return none
  catch e => return some (toString e)

/-- For an inductive type `T` with several constructors Lean defines
`T.ctorIdx` and an unsafe `T.ctorIdx._impl` that reads the constructor's
index off the object, and tells the compiler to use the second for the
first. This confirms that a constant of that name is that function:
`fun xs x => getObjTagNat (T xs) x`. -/
def ctorIdxImplOk (find : Name → Option ConstantInfo) (n : Name) : Bool :=
  match n with
  | .str (.str t "ctorIdx") "_impl" =>
    match find t, find n with
    | some (.inductInfo _), some (.defnInfo v) =>
      let rec body : Expr → Expr
        | .lam _ _ b _ => body b
        | e => e
      match body v.value with
      | .app (.app (.const ``getObjTagNat _) ty) (.bvar 0) => ty.getAppFn.isConstOf t
      | _ => false
    | _, _ => false
  | _ => false

/-- A compiled module, with its declarations taken from its fullest part and,
for each extension, the largest number of entries any part holds. -/
structure Compiled where
  isModule : Bool
  imports : Array Import
  constants : Array ConstantInfo
  entries : Array (Name × Array EnvExtensionEntry)

def readCompiled (path : System.FilePath) : IO Compiled := do
  let (main, _) ← readModuleData path
  if !main.isModule then
    return { isModule := false, imports := main.imports, constants := main.constants,
             entries := main.entries }
  let parts ← readModuleDataParts
    #[path, path.addExtension "server", path.addExtension "private"]
  let some (full, _) := parts.back? | throw (IO.userError s!"{path}: no parts")
  let mut entries : Array (Name × Array EnvExtensionEntry) := #[]
  for (md, _) in parts do
    for (n, es) in md.entries do
      match entries.findIdx? (·.1 == n) with
      | some i => if es.size > entries[i]!.2.size then entries := entries.set! i (n, es)
      | none => entries := entries.push (n, es)
  return { isModule := true, imports := full.imports, constants := full.constants, entries }

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def isUnsafeConst : ConstantInfo → Bool
  | .defnInfo v => v.safety != .safe
  | .opaqueInfo v => v.isUnsafe
  | .inductInfo v => v.isUnsafe
  | .ctorInfo v => v.isUnsafe
  | .recInfo v => v.isUnsafe
  | .axiomInfo v => v.isUnsafe
  | _ => false

/-- Axioms reachable from `start`, by walking every constant each one uses. -/
partial def axiomsOf (find : Name → Option ConstantInfo) (start : Array Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  let mut todo := start.toList
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      match find n with
      | none => pure ()
      | some ci =>
        if let .axiomInfo _ := ci then out := out.push n
        for m in ci.getUsedConstantsAsSet do
          if !seen.contains m then todo := m :: todo
  return out

/-- One binder domain or result of a type: a bare constant, or something else. -/
def describe (e : Expr) : Json :=
  match e with
  | .const n [] => Json.mkObj [("const", toString n)]
  | .const n _ => Json.mkObj [("const", toString n), ("universes", true)]
  | _ => Json.mkObj [("other", true)]

/-- The telescope of a type, read syntactically: no unfolding, no reduction. -/
partial def telescope (e : Expr) (doms : Array Json := #[]) (dependent : Bool := false) :
    Array Json × Json × Bool :=
  match e with
  | .forallE _ d b _ => telescope b (doms.push (describe d)) (dependent || b.hasLooseBVars)
  | .mdata _ b => telescope b doms dependent
  | _ => (doms, describe e, dependent)

def constJson (find : Name → Option ConstantInfo) (n : Name) : Json :=
  match find n with
  | none => Json.null
  | some ci =>
    let (doms, res, dep) := telescope ci.type
    Json.mkObj [
      ("kind", kindOf ci),
      ("level_params", ci.levelParams.length),
      ("is_sort", ci.type.isSort),
      ("domains", Json.arr doms),
      ("result", res),
      ("dependent", dep)]

/-- Module roots that hold contributed code. Everything else on the search
path (the toolchain, the project's dependencies) is the maintainers'. -/
def projectRoots : List Name := [`Spec, `Iface, `Lib, `Contrib, `Link]

def extensionsOf (c : Compiled) : Array Name :=
  c.entries.filter (·.2.size > 0) |>.map (·.1)

/-- Loading a module's extension entries can run code the module's author
wrote (an initializer, a parser, a macro). So the full environment is loaded
only when every contributed module in sight adds entries to listed
extensions alone, and initializers are never on the list.

Entries of `implemented_by` are a table of name pairs: reading them runs
nothing, and the check made in the loaded environment (an equation between
terms) does not consult the table. Whether a module may HAVE such entries is
decided from the counts reported below, not here. -/
def loadable (allowed : Array Name) (mods : Array (Name × Compiled)) : Option String :=
  mods.findSome? fun (m, c) =>
    (extensionsOf c).findSome? fun e =>
      if e == `Lean.Compiler.implementedByAttr then none
      else if e == `Lean.regularInitAttr || e == `Lean.builtinInitAttr || !allowed.contains e then
        some s!"not loaded: {m} adds to {e}"
      else none

unsafe def probeModule (allowed : Array Name) (mod : Name) : IO Json := do
  let sp ← searchPathRef.get
  let some path ← sp.findWithExt "olean" mod
    | return Json.mkObj [("module", toString mod), ("found", false)]
  let md ← readCompiled path
  let imports := md.imports.map (·.module)
  -- The environment of the module's imports, each with all its parts.
  -- Extensions are not loaded and no initializer runs.
  let base ← importModules md.imports {} (trustLevel := 0)
  let mut consts : Std.HashMap Name ConstantInfo := {}
  for ci in md.constants do consts := consts.insert ci.name ci
  -- The module's own declarations are re-checked by the kernel on top of its
  -- imports, so a compiled file that holds more than the kernel accepts is
  -- caught here.
  let (kenv, replayErr) ← (do
      let kenv ← Kernel.Environment.replay consts base.toKernelEnv
      pure (kenv, none)) <|> (pure (base.toKernelEnv, some "kernel replay failed"))
  -- After a failed replay the facts below describe what the file CLAIMS.
  let find : Name → Option ConstantInfo := fun n =>
    match consts[n]? with
    | some ci => some ci
    | none => kenv.find? n
  let names := md.constants.map (·.name)
  let twins := names.filter fun n => match n with
    | .str _ s => s == unsafeRec
    | _ => false
  -- Compiler copies are judged in the module's full environment, which is
  -- only worth loading when the replay passed and there is a copy to judge.
  let mut twinWhy : Std.HashMap Name String := {}
  for n in names do
    if ctorIdxImplOk find n then twinWhy := twinWhy.insert n ""
  if replayErr.isNone && !twins.isEmpty then
    let mut inSight : Array (Name × Compiled) := #[(mod, md)]
    for m in base.header.moduleNames do
      if projectRoots.contains m.getRoot then
        if let some p ← sp.findWithExt "olean" m then inSight := inSight.push (m, ← readCompiled p)
    match loadable allowed inSight with
    | some why => for t in twins do twinWhy := twinWhy.insert t why
    | none =>
      -- Each import switches initializer execution back off.
      enableInitializersExecution
      let full ← importModules #[{ module := mod, importAll := true }] {} (trustLevel := 0)
        (loadExts := true)
      for t in twins do
        twinWhy := twinWhy.insert t ((← twinOk full t).getD "")
  let decls := md.constants.map fun ci =>
    let twin : List (String × Json) := match twinWhy.get? ci.name with
      | some "" => [("twin_ok", true)]
      | some why => [("twin_ok", false), ("twin_why", why)]
      | none => []
    Json.mkObj <| [
      ("name", Json.str (toString ci.name)), ("kind", Json.str (kindOf ci)),
      ("unsafe", Json.bool (isUnsafeConst ci)), ("private", Json.bool (isPrivateName ci.name))] ++ twin
  -- The compiler's own pairs `T.ctorIdx ↦ T.ctorIdx._impl`, confirmed above,
  -- are not counted as uses of `implemented_by`.
  let count (n : Name) (es : Array EnvExtensionEntry) : Nat :=
    if n == `Lean.Compiler.implementedByAttr then
      let pairs : Array (Name × Name) := unsafeCast es
      (pairs.filter fun (f, g) => !(g == f ++ `_impl && ctorIdxImplOk find g)).size
    else es.size
  let exts := md.entries.filterMap fun (n, es) =>
    let k := count n es
    if k == 0 then none else some (Json.mkObj [("name", toString n), ("entries", k)])
  return Json.mkObj [
    ("module", toString mod),
    ("found", true),
    ("is_module", md.isModule),
    ("imports", Json.arr (imports.map (Json.str ∘ toString))),
    ("replay_ok", replayErr.isNone),
    ("declarations", Json.arr decls),
    ("extensions", Json.arr exts),
    ("axioms", Json.arr ((axiomsOf find names).map (Json.str ∘ toString))),
    ("self", constJson find mod),
    ("term", constJson find (mod ++ `term))]

/-- A module that cannot be read is reported as not found, with the reason. -/
unsafe def probe (allowed : Array Name) (mod : Name) : IO Json := do
  try probeModule allowed mod
  catch e =>
    return Json.mkObj [("module", toString mod), ("found", false), ("error", toString e)]

end Rave.Probe

/-- `rave-probe [--extensions FILE] MODULE...`. FILE lists, one per line, the
extensions a contributed module may add entries to; without it no compiler
copy is confirmed. -/
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let (allowed, mods) ← match args with
    | "--extensions" :: file :: rest =>
      pure (((← IO.FS.lines file).filter (· != "")).map String.toName, rest)
    | _ => pure (#[], args)
  for a in mods do
    let j ← Rave.Probe.probe allowed a.toName
    IO.println j.compress
  return 0
