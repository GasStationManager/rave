/-
rave-export: write a linked root out as text, for the judge and the generator.

This program loads a project's compiled modules, so it runs inside the
sandbox and nothing it writes is trusted. Its output is text in the format of
Lean's own exporter, read back by parsers that check every line:

* `main`: the root term and everything it depends on, plus, for each
  recursive function among them, the unfolding lemma Lean derives for it.
  `lake comparator` judges this file and `rave-gen` compiles from it.
* `twins`: the recursive copies (`f._unsafe_rec`) the compiler works from.
  `rave-gen` uses one only after the kernel has confirmed, with the unfolding
  lemma, that it states the function's own equation.
* `hints`: for each copy the name of its lemma, and for each sparse case
  split the type and constructors it was built for. `rave-gen` treats these as
  suggestions and checks each one.

Only constants of the project's own modules get copies and hints: the
generator takes the toolchain's and the dependencies' code as built.

usage: rave-export <module> <root constant> <main.export> <twins.export> <hints.json> <project root>...
-/
import Lean
import LeanExport.Basic
open Lean Meta

namespace RaveExport

def unsafeRec : String := "_unsafe_rec"

def twinOf (f : Name) : Name := .str f unsafeRec

/-- Every constant reachable from `roots` through types and values, following
a function's recursive copy as well when it has one. -/
partial def closure (env : Environment) (roots : Array Name) (ours : Name → Bool) :
    NameSet × Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut twins : Array Name := #[]
  let mut todo := roots
  while h : todo.size > 0 do
    let c := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    let mut used := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
    match ci with
    | .inductInfo v => used := used ++ v.ctors.toArray ++ v.all.toArray
    | .ctorInfo v => used := used.push v.induct
    | .recInfo v => used := used ++ v.all.toArray
    | _ => pure ()
    if ci matches .defnInfo _ && ours c then
      -- A copy is reached from its function, or from another copy's body.
      match c with
      | .str _ s => if s == unsafeRec then twins := twins.push c
      | _ => pure ()
      let t := twinOf c
      if env.contains t then used := used.push t
    for u in used do
      unless seen.contains u do todo := todo.push u
  return (seen, twins)

/-- Constants `lake comparator` expects in every export it judges: the ones
Lean's kernel treats specially. -/
def kernelNames : List Name := [
  ``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind, ``propext, ``Classical.choice, ``Quot.sound,
  ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div, ``Nat.mod, ``Nat.beq,
  ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight,
  ``String.ofList, ``Char.ofNat, ``List, ``eagerReduce, ``Nat, ``String, `String.mk, ``Char,
  ``optParam, ``autoParam, ``semiOutParam, ``outParam]

def toFile (path : String) (act : IO Unit) : IO Unit := do
  let h ← IO.FS.Handle.mk path .write
  let old ← IO.setStdout (IO.FS.Stream.ofHandle h)
  try act finally
    let _ ← IO.setStdout old
    h.flush

def run (mod root : Name) (mainOut twinsOut hintsOut : String) (projectRoots : List Name) :
    IO Unit := do
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let env ← importModules #[{ module := mod, importAll := true }] {} (trustLevel := 0)
    (loadExts := true)
  unless env.contains root do throw (IO.userError s!"no constant {root} in {mod}")
  let ours (c : Name) : Bool :=
    match env.getModuleIdxFor? c with
    | some i => projectRoots.contains env.header.moduleNames[i]!.getRoot
    | none => true
  let (seen, twins) := closure env #[root] ours
  -- Derive the unfolding lemma of every function that has a recursive copy.
  let ctx : Core.Context := { fileName := "<rave-export>", fileMap := default }
  let derive : MetaM (Array (Name × Name)) := do
    let mut out := #[]
    for t in twins do
      let .str f _ := t | continue
      try
        if let some eqn ← getUnfoldEqnFor? f (nonRec := false) then out := out.push (t, eqn)
        else IO.eprintln s!"rave-export: Lean derives no unfolding lemma for {f}"
      catch e => IO.eprintln s!"rave-export: no unfolding lemma for {f}: {← e.toMessageData.toString}"
    return out
  let (lemmas, s) ← (derive.run' {} {}).toIO ctx { env }
  let env := s.env
  let mut sparse : Array Json := #[]
  for c in seen do
    unless ours c do continue
    if let some info := getSparseCasesOnInfoCore env c then
      sparse := sparse.push <| Json.mkObj [
        ("name", toJson c), ("inductive", toJson info.indName),
        ("constructors", toJson info.insterestingCtors)]
  toFile mainOut <| LeanExport.dumpEnv env
    (some (kernelNames.filter env.contains ++ root :: lemmas.toList.map (·.2)))
  toFile twinsOut <| LeanExport.dumpEnv env (some twins.toList)
  IO.FS.writeFile hintsOut <| (Json.mkObj [
    ("twins", Json.mkObj (lemmas.toList.map fun (t, e) => (t.toString (escape := false), toJson e))),
    ("sparse", Json.arr sparse)]).pretty ++ "\n"

end RaveExport

def main (args : List String) : IO UInt32 := do
  match args with
  | mod :: root :: mainOut :: twinsOut :: hintsOut :: roots =>
    try
      RaveExport.run mod.toName root.toName mainOut twinsOut hintsOut (roots.map String.toName)
      return 0
    catch e =>
      IO.eprintln s!"rave-export: {e}"
      return 1
  | _ =>
    IO.eprintln "usage: rave-export <module> <root constant> <main.export> <twins.export> <hints.json> <project root>..."
    return 2
