import RaveCore.Status

/-!
# Link

One chosen contribution per interface, composed into a closed term for a
root. The default choice is the witness.
-/

namespace Rave

/-- A choice of contribution (by id) per interface. -/
abbrev Selection := List (Iface × Nat)

def selectionOfWitnesses (ws : List Witness) : Selection :=
  ws.map fun w => (w.iface, w.contrib)

/-- The contribution a selection names for `i`, if it exists and provides `i`. -/
def chosen (cs : List Contribution) (sel : Selection) (i : Iface) : Option Contribution :=
  match sel.find? (·.1 == i) with
  | none => none
  | some (_, id) => cs.find? fun c => c.id == id && c.provides == i

def reachStep (cs : List Contribution) (sel : Selection) (seen : List Iface) : List Iface :=
  addNew seen (seen.flatMap fun i =>
    match chosen cs sel i with
    | some c => c.requires
    | none => [])

def reachLoop (cs : List Contribution) (sel : Selection) : Nat → List Iface → List Iface
  | 0, seen => seen
  | fuel + 1, seen =>
    let seen' := reachStep cs sel seen
    if seen'.length == seen.length then seen else reachLoop cs sel fuel seen'

/-- The interfaces the selection uses to build `root`. -/
def reach (cs : List Contribution) (sel : Selection) (root : Iface) : List Iface :=
  reachLoop cs sel ((cs.map (·.requires.length)).foldl (· + ·) 0 + 1) [root]

/-- One line of a link: `iface` is built by applying contribution `contrib`
to the terms already built for `args`. -/
structure Binding where
  iface : Iface
  contrib : Nat
  args : List Iface
  deriving Repr, BEq

def bindingOf (cs : List Contribution) (sel : Selection) (i : Iface) : Option Binding :=
  (chosen cs sel i).map fun c => ⟨i, c.id, c.requires⟩

/-- Emit the interfaces whose requirements are all emitted, until none are
left. Stuck with interfaces left means a cycle or a missing choice. -/
def orderLoop (cs : List Contribution) (sel : Selection) :
    Nat → List Iface → List Binding → Option (List Binding)
  | _, [], done => some done
  | 0, _ :: _, _ => none
  | fuel + 1, todo, done =>
    let isReady := fun i =>
      match chosen cs sel i with
      | some c => c.requires.all fun r => done.any (·.iface == r)
      | none => false
    let now := todo.filter isReady
    if now.isEmpty then none
    else orderLoop cs sel fuel (todo.filter (!isReady ·)) (done ++ now.filterMap (bindingOf cs sel))

/-- The link of `root` under a selection: bindings in dependency order, the
root's last among those it needs. `none` if the selection is cyclic or names
something that is not there. -/
def link (cs : List Contribution) (sel : Selection) (root : Iface) : Option (List Binding) :=
  let r := reach cs sel root
  orderLoop cs sel r.length r []

/-- The default link: follow the witnesses. -/
def defaultLink (cs : List Contribution) (root : Iface) : Option (List Binding) :=
  link cs (selectionOfWitnesses (witnesses cs)) root

/-! ## The link as a Lean file -/

def lineName (bs : List Binding) (i : Iface) : String :=
  match bs.findIdx? (·.iface == i) with
  | some k => s!"l{k}"
  | none => "_"

/-- The text of `Link/R<rev>.lean`: one definition per binding, then `term`.
Each contribution's term is applied with `@`: its requirements are read off
its type with no regard to how the binders are written, so they are given the
same way, and a plan that takes a requirement implicitly links like any other.
The section is `noncomputable` because the program of a root is not taken from
this file's compiled code: it is generated from the checked terms. -/
def render (rev : Nat) (root : Iface) (bs : List Binding) : String :=
  let imports := (addNew [] (bs.map (·.contrib))).map fun id => s!"public import Contrib.P{id}\n"
  let lines := bs.map fun b =>
    let args := b.args.map fun a => " " ++ lineName bs a
    s!"def {lineName bs b.iface} : {b.iface} := @Contrib.P{b.contrib}.term{String.join args}\n"
  "module\n" ++ String.join imports
    ++ s!"\n@[expose] public section\nnamespace Link.R{rev}\nnoncomputable section\n\n"
    ++ String.join lines
    ++ s!"def term : {root} := {lineName bs root}\n\nend\nend Link.R{rev}\n"

/-- The challenge for a link: the root's type with nothing behind it. A
checker that compares the link against this file establishes that the link's
`term` has the root's type as the specification states it. It imports the
specification and nothing contributed. -/
def renderChallenge (rev : Nat) (root : Iface) (specModules : List String) : String :=
  "module\n" ++ String.join (specModules.map fun m => s!"public import {m}\n")
    ++ s!"\npublic section\nnamespace Link.R{rev}\n\ndef term : {root} := sorry\n\nend Link.R{rev}\n"

end Rave
