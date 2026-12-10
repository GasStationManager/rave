/-!
# The data model

Backend-neutral. An interface is a name. A contribution is one checked
judgment "requires I₁ … Iₙ, provides I", identified by the number of the
pull request that carried it.

Nothing in the core imports more than `Init`: the definitions below are meant
to be proved about.
-/

namespace Rave

/-- An interface id. In the Lean backend, the name of a closed type. -/
abbrev Iface := String

/-- The interface nothing can meet. A contribution providing it is a
refutation of what it requires. -/
def bottom : Iface := "False"

structure Contribution where
  /-- The pull request number. Unique by assignment. -/
  id : Nat
  provides : Iface
  /-- In argument order, with repeats: the link applies the term to these. -/
  requires : List Iface
  /-- Contributions whose files this one imports (white-box reuse). -/
  imports : List Nat
  /-- A verification record covers it. -/
  verified : Bool
  deriving Repr, BEq, Inhabited

inductive Level where
  | compiled
  | verified
  deriving Repr, BEq, DecidableEq

/-- The contributions that count at an evidence level. -/
def atLevel (l : Level) (cs : List Contribution) : List Contribution :=
  match l with
  | .compiled => cs
  | .verified => cs.filter (·.verified)

/-- Append without repeating. Keeps first occurrences, in order. -/
def addNew {α} [BEq α] (acc : List α) (xs : List α) : List α :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) acc

end Rave
