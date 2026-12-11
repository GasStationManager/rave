/-
rave-gen: build a root's program from its checked terms.

A project build runs code its contributors wrote, so no file such a build
leaves behind can be trusted to hold the program the kernel-checked terms
describe. This program produces the C source from the terms instead. It reads

* the compiled modules of the toolchain, the project's dependencies and its
  `Spec`, built where no contributed code ran; and
* the text export of the root term (`rave-export`), which it parses line by
  line. It never loads a compiled module a contributor's build wrote.

Every contributed constant is added through the kernel. Nothing a contributor
wrote besides those terms reaches the compiler:

* An inductive type's helper definitions (`casesOn`, `ctorIdx`,
  `noConfusion`, ...) are derived here by Lean's own constructions, which
  also set the marks the compiler reads. The exported ones must be equal.
* A sparse case split is rebuilt from the hint and must be equal.
* A recursive function is compiled from its recursive copy only after the
  kernel accepts that the copy states the function's own unfolding equation.
* `implemented_by`, `extern`, `csimp`, `inline` and every other attribute a
  contributor set are absent: they are not part of the export.

Then it defines `main := run root`, compiles all of it as one module and
writes the C file. A definition that cannot be compiled is skipped; the run
fails if `main` needs it.
-/
import Lean
import LeanExport.Parse
open Lean Meta

namespace RaveGen

structure Config where
  exportFile : String := ""
  twinsFile : String := ""
  hintsFile : String := ""
  imports : Array Name := #[]
  root : Name := .anonymous
  rootType : Name := .anonymous
  run : Name := .anonymous
  moduleName : Name := `RaveProgram
  cOut : String := ""
  axioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

structure SparseHint where
  ind : Name
  ctors : Array Name

structure St where
  /-- Every constant of the export. -/
  consts : Std.HashMap Name ConstantInfo := {}
  sparse : Std.HashMap Name SparseHint := {}
  visiting : NameSet := {}
  /-- Constants this run added from the export, in order. -/
  added : Array Name := #[]
  /-- Constants this run derived. -/
  derived : NameSet := {}

abbrev M := StateRefT St MetaM

def unsafeRec : String := "_unsafe_rec"

/-- A term as the export holds it: no annotations, and no mark on a `let`
saying its body does not depend on it. Neither changes what a term means. -/
partial def strip (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ b => some (strip b)
    | .letE n t v b true => some (.letE n (strip t) (strip v) (strip b) false)
    | _ => none

/-- Equal up to bound-variable names and what `strip` removes. -/
def sameExpr (a b : Expr) : Bool := strip a == strip b

def sameConst (a b : ConstantInfo) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && sameExpr a.type b.type &&
  match a, b with
  | .defnInfo x, .defnInfo y => x.safety == y.safety && sameExpr x.value y.value
  | .thmInfo x, .thmInfo y => sameExpr x.value y.value
  | .opaqueInfo x, .opaqueInfo y => x.isUnsafe == y.isUnsafe && sameExpr x.value y.value
  | .axiomInfo x, .axiomInfo y => x.isUnsafe == y.isUnsafe
  | .quotInfo x, .quotInfo y => x.kind == y.kind
  | .inductInfo x, .inductInfo y =>
    x.numParams == y.numParams && x.numIndices == y.numIndices && x.all == y.all &&
    x.ctors == y.ctors && x.isUnsafe == y.isUnsafe
  | .ctorInfo x, .ctorInfo y =>
    x.induct == y.induct && x.cidx == y.cidx && x.numParams == y.numParams &&
    x.numFields == y.numFields && x.isUnsafe == y.isUnsafe
  | .recInfo x, .recInfo y =>
    x.all == y.all && x.numParams == y.numParams && x.numIndices == y.numIndices &&
    x.numMotives == y.numMotives && x.numMinors == y.numMinors && x.k == y.k &&
    x.isUnsafe == y.isUnsafe && x.rules.length == y.rules.length &&
    (x.rules.zip y.rules).all fun (r, s) =>
      r.ctor == s.ctor && r.nfields == s.nfields && sameExpr r.rhs s.rhs
  | _, _ => false

/-- The first place two terms differ, for error messages. -/
partial def firstDiff (a b : Expr) : Option String :=
  if a == b then none else
  match a, b with
  | .app f x, .app g y => firstDiff f g <|> firstDiff x y
  | .lam _ t u _, .lam _ t' u' _ => firstDiff t t' <|> firstDiff u u'
  | .forallE _ t u _, .forallE _ t' u' _ => firstDiff t t' <|> firstDiff u u'
  | .letE _ t v u _, .letE _ t' v' u' _ => firstDiff t t' <|> firstDiff v v' <|> firstDiff u u'
  | .proj s i x, .proj s' i' y =>
    if s != s' || i != i' then some s!"{a} against {b}" else firstDiff x y
  | _, _ => some s!"{a} against {b}"

def whereDiffer (a b : ConstantInfo) : String :=
  if a.levelParams != b.levelParams then s!"universe parameters {a.levelParams} against {b.levelParams}"
  else match firstDiff (strip a.type) (strip b.type) with
    | some d => s!"type: {d}"
    | none =>
      let val : ConstantInfo → Option Expr
        | .defnInfo v => some v.value
        | .thmInfo v => some v.value
        | .opaqueInfo v => some v.value
        | _ => none
      match val a, val b with
      | some x, some y => (firstDiff (strip x) (strip y)).map ("value: " ++ ·) |>.getD "elsewhere"
      | _, _ => "elsewhere"

def describe : ConstantInfo → String
  | .axiomInfo _ => "an axiom"
  | .defnInfo _ => "a definition"
  | .thmInfo _ => "a theorem"
  | .opaqueInfo _ => "an opaque constant"
  | .quotInfo _ => "a quotient primitive"
  | .inductInfo _ => "an inductive type"
  | .ctorInfo _ => "a constructor"
  | .recInfo _ => "a recursor"

def usedBy (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]

/-- Run a construction; if it fails, leave no trace of it. -/
def attempt (x : MetaM Unit) : M Unit := do
  let s ← (Meta.saveState : MetaM _)
  try x catch _ => (s.restore : MetaM Unit)

/-- What Lean's `inductive` command derives after the kernel accepts a type. -/
def deriveHelpers (block : List Name) : M Unit := do
  let before := (← getEnv).constants.map₂
  attempt (Lean.compileDecls block.toArray)
  for n in block do
    attempt (mkCasesOn n)
    attempt (mkRecOn n)
    attempt (mkCtorIdx n)
    attempt (mkCtorElim n)
    attempt (mkNoConfusion n)
    attempt (mkBelow n)
  for n in block do
    attempt (mkBRecOn n)
  let after := (← getEnv).constants.map₂
  let fresh := after.foldl (init := (#[] : Array Name)) fun acc n _ =>
    if before.contains n then acc else acc.push n
  modify fun s => { s with derived := fresh.foldl (·.insert ·) s.derived }

/-- For a nested inductive type the kernel adds extra recursors (`T.rec_1`,
...). As Lean's `inductive` command does, make them visible. -/
def addAuxRecs (types : List Name) : M Unit := do
  for t in types do
    let mut i := 1
    while true do
      let auxRecName := t ++ `rec |>.appendIndexAfter i
      let env ← getEnv
      let some const := env.toKernelEnv.find? auxRecName | break
      let res ← env.addConstAsync auxRecName .recursor
      res.commitConst res.asyncEnv (info? := const)
      res.commitCheckEnv res.asyncEnv
      setEnv res.mainEnv
      i := i + 1

/-- Is `v` the sparse case split Lean builds for `hint`? -/
def sparseOk (v : DefinitionVal) (hint : SparseHint) : M Bool := do
  let s ← (Meta.saveState : MetaM _)
  let ok ← try
      let n ← mkSparseCasesOn hint.ind hint.ctors
      let ci ← getConstInfo n
      pure (ci.levelParams == v.levelParams && sameExpr ci.type v.type &&
        sameExpr ci.value! v.value)
    catch _ => pure false
  (s.restore : MetaM Unit)
  return ok

/-- Add `c` from the export through the kernel, after everything it uses. -/
partial def need (c : Name) : M Unit := do
  if (← getEnv).contains c then return
  let st ← get
  if st.visiting.contains c then throwError "the export is circular at {c}"
  let some ci := st.consts[c]? | throwError "the export does not define {c}"
  modify fun s => { s with visiting := s.visiting.insert c }
  let record : M Unit := modify fun s => { s with added := s.added.push c }
  match ci with
  | .axiomInfo _ => throwError "{c} is an axiom"
  | .quotInfo _ => throwError "{c}: quotients belong to the toolchain"
  | .defnInfo v =>
    unless v.safety == .safe do throwError "{c} is not a safe definition"
    (usedBy ci).forM need
    -- Adding what `c` uses may have derived `c` itself (a type's helper).
    if (← getEnv).contains c then return
    match st.sparse[c]? with
    | some hint =>
      need hint.ind
      unless ← sparseOk v hint do
        throwError "{c} is not the sparse case split of {hint.ind} it is said to be"
      addDecl (.defnDecl v)
      setReducibleAttribute c
      modifyEnv (markSparseCasesOn · c)
    | none => addDecl (.defnDecl v)
    record
  | .thmInfo v =>
    (usedBy ci).forM need
    if (← getEnv).contains c then return
    addDecl (.thmDecl v)
    record
  | .opaqueInfo _ =>
    -- `partial def` and `initialize` leave an opaque constant whose term is
    -- a placeholder: what the ordinary build runs for it is not in the term.
    throwError "{c} is an opaque constant: its term does not say what it runs"
  | .inductInfo v =>
    if v.isUnsafe then throwError "{c} is unsafe"
    let mut types : Array InductiveType := #[]
    let mut own : NameSet := {}
    for t in v.all do
      let some (.inductInfo tv) := st.consts[t]? | throwError "the export does not define {t}"
      own := own.insert t
      let mut ctors : Array Constructor := #[]
      for cn in tv.ctors do
        let some (.ctorInfo cv) := st.consts[cn]? | throwError "the export does not define {cn}"
        own := own.insert cn
        ctors := ctors.push { name := cn, type := cv.type }
      types := types.push { name := t, type := tv.type, ctors := ctors.toList }
    for t in types do
      for u in t.type.getUsedConstants ++ t.ctors.toArray.flatMap (·.type.getUsedConstants) do
        unless own.contains u do need u
    addDecl (.inductDecl v.levelParams v.numParams types.toList false)
    addAuxRecs v.all
    modify fun s => { s with added := s.added ++ v.all.toArray }
    deriveHelpers v.all
  | .ctorInfo v =>
    need v.induct
    unless (← getEnv).contains c do throwError "{c} is not a constructor of {v.induct}"
  | .recInfo v =>
    v.all.forM need
    unless (← getEnv).contains c do throwError "{c} is not a recursor of {v.all}"

def untwin (e : Expr) : Expr :=
  e.replace fun
    | .const (.str f s) us => if s == unsafeRec then some (.const f us) else none
    | _ => none

/-- Have the kernel confirm that the recursive copy `t` of `f` states `f`'s
own equation: the lemma's statement with the copy's body as its right side
must be what the lemma proves. Code compiled from the copy then returns
`f`'s value whenever it returns. -/
def twinStatement (f : Name) (tv : DefinitionVal) (lemmaName : Name) : MetaM Declaration := do
  let ei ← getConstInfo lemmaName
  unless ei matches .thmInfo _ do throwError "{lemmaName} is not a theorem"
  let stmt ← forallTelescope ei.type fun xs body => do
    let some (_, lhs, _) := body.eq? | throwError "{lemmaName} is not an equation"
    unless lhs.getAppFn.isConstOf f && lhs.getAppArgs == xs do
      throwError "{lemmaName} is not an unfolding lemma for {f}"
    unless tv.levelParams.length == lhs.getAppFn.constLevels!.length do
      throwError "universe parameters differ"
    let value := tv.value.instantiateLevelParams tv.levelParams lhs.getAppFn.constLevels!
    mkForallFVars xs (mkApp body.appFn! ((untwin value).beta xs))
  return .thmDecl {
    name := tv.name ++ `rave_check, levelParams := ei.levelParams, type := stmt,
    value := mkConst lemmaName (ei.levelParams.map mkLevelParam) }

/-- Check and add the recursive copies. Returns each function with a copy. -/
def addTwins (twins : Std.HashMap Name ConstantInfo) (lemmas : Std.HashMap Name Name)
    (isNew : Name → Bool) : M NameSet := do
  let mut done : NameSet := {}
  let mut fns : NameSet := {}
  let names := twins.toArray.filterMap (fun (n, ci) =>
    match ci with
    | .defnInfo v => if v.safety == .partial then some n else none
    | _ => none) |>.qsort Name.lt
  for t in names do
    if done.contains t then continue
    let some (.defnInfo v) := twins[t]? | continue
    let mut block : Array DefinitionVal := #[]
    for b in v.all do
      let some (.defnInfo bv) := twins[b]? | throwError "the export does not define {b}"
      unless bv.safety == .partial do throwError "{b} is not a recursive copy"
      block := block.push bv
      done := done.insert b
    let own : NameSet := block.foldl (·.insert ·.name) {}
    -- Copies of toolchain functions are not ours to compile.
    let fnOf (b : Name) : Name := match b with | .str f _ => f | _ => b
    unless block.all (fun bv => isNew (fnOf bv.name)) do continue
    for bv in block do
      let .str f s := bv.name | throwError "{bv.name} is not a recursive copy"
      unless s == unsafeRec do throwError "{bv.name} is not a recursive copy"
      let some (.defnInfo fv) := (← getEnv).find? f | throwError "no definition {f}"
      unless fv.safety == .safe && fv.levelParams == bv.levelParams && sameExpr fv.type bv.type do
        throwError "{bv.name} does not have the type of {f}"
      for u in bv.value.getUsedConstants do
        unless own.contains u do need u
      let some lemmaName := lemmas[bv.name]? | throwError "no unfolding lemma named for {f}"
      need lemmaName
      let s ← (Meta.saveState : MetaM _)
      try
        addDecl (← twinStatement f bv lemmaName)
      catch e =>
        throwError "{bv.name} does not state the equation of {f}: {e.toMessageData}"
      (s.restore : MetaM Unit)
      fns := fns.insert f
    -- A mutual block even for one copy: only then may its body name itself.
    addDecl (.mutualDefnDecl block.toList)
  return fns

/-- Strongly connected components, callees first. -/
partial def components (nodes : Array Name) (succ : Name → Array Name) : Array (Array Name) := Id.run do
  let mut index : Std.HashMap Name Nat := {}
  let mut low : Std.HashMap Name Nat := {}
  let mut onStack : NameSet := {}
  let mut stack : Array Name := #[]
  let mut out : Array (Array Name) := #[]
  let mut counter := 0
  -- Iterative Tarjan: frames of (node, next successor).
  for root in nodes do
    if index.contains root then continue
    let mut frames : Array (Name × Nat) := #[(root, 0)]
    index := index.insert root counter; low := low.insert root counter
    counter := counter + 1
    stack := stack.push root; onStack := onStack.insert root
    while h : frames.size > 0 do
      let (v, i) := frames[frames.size - 1]
      let ss := succ v
      if h' : i < ss.size then
        let w := ss[i]
        frames := frames.set! (frames.size - 1) (v, i + 1)
        if !index.contains w then
          index := index.insert w counter; low := low.insert w counter
          counter := counter + 1
          stack := stack.push w; onStack := onStack.insert w
          frames := frames.push (w, 0)
        else if onStack.contains w then
          low := low.insert v (min low[v]! index[w]!)
      else
        frames := frames.pop
        if let some (p, _) := frames.back? then
          low := low.insert p (min low[p]! low[v]!)
        if low[v]! == index[v]! then
          let mut comp := #[]
          repeat
            let w := stack.back!
            stack := stack.pop; onStack := onStack.erase w
            comp := comp.push w
            if w == v then break
          out := out.push comp
  return out

def readExport (path : String) : IO LeanExport.ExportedEnv := do
  let h ← IO.FS.Handle.mk path .read
  LeanExport.parseStream (IO.FS.Stream.ofHandle h)

def nameOf (j : Json) : Except String Name := do
  let s ← j.getStr?
  return s.toName

def readHints (path : String) :
    IO (Std.HashMap Name Name × Std.HashMap Name SparseHint) := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let get : Except String _ := do
    let mut lemmas : Std.HashMap Name Name := {}
    for (k, v) in (← (← j.getObjVal? "twins").getObj?).toArray do
      lemmas := lemmas.insert k.toName (← nameOf v)
    let mut sparse : Std.HashMap Name SparseHint := {}
    for e in ← (← j.getObjVal? "sparse").getArr? do
      let ctors ← (← (← e.getObjVal? "constructors").getArr?).mapM nameOf
      sparse := sparse.insert (← nameOf (← e.getObjVal? "name"))
        { ind := ← nameOf (← e.getObjVal? "inductive"), ctors }
    return (lemmas, sparse)
  IO.ofExcept get

structure Report where
  added : Nat
  compiled : Array Name
  skipped : Array (Name × String)
  twins : Array Name
  axioms : Array Name
  modules : Array Name

def generate (cfg : Config) : M Report := do
  let exported ← readExport cfg.exportFile
  let twinFile ← readExport cfg.twinsFile
  let (lemmas, sparse) ← readHints cfg.hintsFile
  let base := (← getEnv)
  -- The copies' file repeats what they use; anything new there is checked the same way.
  let mut consts := exported.constMap
  for (n, ci) in twinFile.constMap do
    if let .defnInfo v := ci then
      if v.safety == .partial then continue
    match consts[n]? with
    | some ci' => unless sameConst ci ci' do throwError "the two exports disagree about {n}"
    | none => consts := consts.insert n ci
  set ({ consts, sparse } : St)
  for n in exported.constOrder do need n
  -- Whatever the export says about a constant must be what this environment holds.
  let check (n : Name) (ci : ConstantInfo) : M Unit := do
    let some mine := (← getEnv).find? n | throwError "{n} was not added"
    unless sameConst ci mine do
      if base.contains n then throwError "the export disagrees with the toolchain or the project's dependencies about {n} ({describe ci} against {describe mine}; {whereDiffer ci mine})"
      else if (← get).derived.contains n then throwError "{n} is not the definition Lean derives"
      else throwError "{n} differs from its export"
  for n in exported.constOrder do
    if let some ci := consts[n]? then check n ci
  let isNew (n : Name) : Bool := !base.contains n
  let twinFns ← addTwins twinFile.constMap lemmas isNew
  for (n, ci) in consts do
    if (← getEnv).contains n then check n ci
  -- The root: a closed term of the root type, with no axiom beyond the permitted ones.
  let rootInfo ← getConstInfo cfg.root
  unless rootInfo.levelParams.isEmpty && rootInfo.type == mkConst cfg.rootType do
    throwError "{cfg.root} does not have type {cfg.rootType}"
  unless isNew cfg.root do throwError "{cfg.root} is not a contributed constant"
  let axioms ← collectAxioms cfg.root
  for a in axioms do
    unless cfg.axioms.contains a do throwError "{cfg.root} depends on the axiom {a}"
  -- Compile every new definition, callees first.
  let env ← getEnv
  let added := (← get).added
  let isNode (n : Name) : Bool :=
    isNew n && (match env.find? n with
      | some (.defnInfo v) => v.safety == .safe
      | _ => false)
  let nodes := added.filter fun n =>
    isNode n && !isAuxRecursor env n && !isNoConfusion env n && !isSparseCasesOn env n &&
    (IR.findEnvDecl env n).isNone
  let nodeSet : NameSet := nodes.foldl (·.insert ·) {}
  let succ (n : Name) : Array Name :=
    let own := match env.find? n with
      | some ci => usedBy ci
      | none => #[]
    let twin := match env.find? (.str n unsafeRec) with
      | some (.defnInfo v) => (untwin v.value).getUsedConstants
      | _ => #[]
    (own ++ twin).filter nodeSet.contains
  let mut compiled := #[]
  let mut skipped := #[]
  for group in components nodes succ do
    let group := group.qsort Name.lt
    let s ← (Meta.saveState : MetaM _)
    try
      Lean.compileDecls group
      let log ← Core.getMessageLog
      if log.hasErrors then
        let msgs ← log.toList.mapM (·.toString)
        throwError "{String.intercalate "; " msgs}"
      let now ← getEnv
      if group.all fun n => (IR.findEnvDecl now n).isSome then
        compiled := compiled ++ group
      else
        skipped := skipped ++ group.map (·, "no code was produced")
    catch e =>
      let msg ← e.toMessageData.toString
      (s.restore : MetaM Unit)
      Core.resetMessageLog
      for n in group do modifyEnv (addNoncomputable · n)
      skipped := skipped ++ group.map (·, msg)
  -- The program: `main := run root`.
  let argsType := mkApp (mkConst ``List [Level.zero]) (mkConst ``String)
  let mainType := mkForall `args .default argsType (mkApp (mkConst ``IO) (mkConst ``UInt32))
  let mainValue := mkLambda `args .default argsType
    (mkApp2 (mkConst cfg.run) (mkConst cfg.root) (.bvar 0))
  addDecl (.defnDecl {
    name := `main, levelParams := [], type := mainType, value := mainValue,
    hints := .abbrev, safety := .safe })
  try
    Lean.compileDecls #[`main]
    if (← Core.getMessageLog).hasErrors then
      let msgs ← (← Core.getMessageLog).toList.mapM (·.toString)
      throwError "{String.intercalate "; " msgs}"
  catch e =>
    let why := skipped.map fun (n, m) => s!"\n  {n}: {m}"
    throwError "the program cannot be compiled: {e.toMessageData}\nnot compiled:{String.join why.toList}"
  unless (IR.findEnvDecl (← getEnv) `main).isSome do throwError "no code was produced for main"
  let c ← Compiler.LCNF.emitC cfg.moduleName
  IO.FS.writeFile cfg.cOut c
  let env ← getEnv
  return {
    added := added.size, compiled, skipped, twins := twinFns.toArray.qsort Name.lt,
    axioms := axioms.qsort Name.lt, modules := env.header.moduleNames }

def parseArgs : List String → Config → Except String Config
  | [], c => pure c
  | "--export" :: v :: r, c => parseArgs r { c with exportFile := v }
  | "--twins" :: v :: r, c => parseArgs r { c with twinsFile := v }
  | "--hints" :: v :: r, c => parseArgs r { c with hintsFile := v }
  | "--import" :: v :: r, c => parseArgs r { c with imports := c.imports.push v.toName }
  | "--root" :: v :: r, c => parseArgs r { c with root := v.toName }
  | "--type" :: v :: r, c => parseArgs r { c with rootType := v.toName }
  | "--run" :: v :: r, c => parseArgs r { c with run := v.toName }
  | "--module" :: v :: r, c => parseArgs r { c with moduleName := v.toName }
  | "--c" :: v :: r, c => parseArgs r { c with cOut := v }
  | a :: _, _ => throw s!"unknown argument {a}"

end RaveGen

/-- `rave-gen uses --export F --root C`: the contributions' terms
(`Contrib.P<n>.term`) that `C` depends on in the export, through any number
of steps. This is read off the text the judge was given, so it says which
contributions that verdict covers. -/
def RaveGen.uses (exportFile : String) (root : Name) : IO (Array Name) := do
  let consts := (← readExport exportFile).constMap
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  let mut todo := [root]
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := consts[n]? | continue
      if let .str (.str (.str .anonymous "Contrib") _) "term" := n then out := out.push n
      for m in ci.getUsedConstantsAsSet do
        if !seen.contains m then todo := m :: todo
  return out

open RaveGen in
def main (args : List String) : IO UInt32 := do
  if let ["uses", "--export", file, "--root", root] := args then
    try
      IO.println (Json.mkObj [("ok", true), ("uses", toJson (← uses file root.toName))]).compress
      return 0
    catch e =>
      IO.println (Json.mkObj [("ok", false), ("error", toString e)]).compress
      return 1
  let cfg ← match parseArgs args {} with
    | .ok c => pure c
    | .error e => IO.eprintln s!"rave-gen: {e}"; return 2
  if cfg.exportFile.isEmpty || cfg.cOut.isEmpty || cfg.root.isAnonymous || cfg.run.isAnonymous then
    IO.eprintln "usage: rave-gen --export F --twins F --hints F --import M ... --root C --type C --run C --module M --c OUT"
    return 2
  try
    initSearchPath (← findSysroot)
    -- Only the toolchain's, the dependencies' and `Spec`'s initializers run here.
    unsafe enableInitializersExecution
    let env ← importModules (cfg.imports.map ({ module := · })) {} (trustLevel := 0)
      (loadExts := true)
    let env := env.setMainModule cfg.moduleName
    let opts : Options := (maxHeartbeats.set {} 0) |> (Elab.async.set · false)
    let ctx : Core.Context := {
      fileName := "<rave-gen>", fileMap := default, options := opts, maxHeartbeats := 0 }
    let (report, _) ← (((generate cfg).run' {}).run' {} {}).toIO ctx { env }
    IO.println <| (Json.mkObj [
      ("ok", true),
      ("added", report.added),
      ("compiled", toJson report.compiled),
      ("skipped", Json.arr (report.skipped.map fun (n, m) =>
        Json.mkObj [("name", toJson n), ("why", m)])),
      ("twins", toJson report.twins),
      ("axioms", toJson report.axioms),
      ("modules", toJson report.modules)]).compress
    return 0
  catch e =>
    IO.println <| (Json.mkObj [("ok", false), ("error", toString e)]).compress
    return 1
