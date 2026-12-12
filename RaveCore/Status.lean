import RaveCore.Model

/-!
# Status

Derived from the merged contributions and stored nowhere.
-/

namespace Rave

/-- Why an interface is solved: the contribution that first established it,
and the round in which it did. Its requirements were established in earlier
rounds. -/
structure Witness where
  iface : Iface
  contrib : Nat
  round : Nat
  deriving Repr, BEq

def established (ws : List Witness) (i : Iface) : Bool :=
  ws.any (·.iface == i)

/-- `c` can establish something new: all it requires is established and what
it provides is not. -/
def ready (ws : List Witness) (c : Contribution) : Bool :=
  !established ws c.provides && c.requires.all (established ws)

/-- Keep the lowest id per interface among the contributions ready in one
round. -/
def pick (r : Nat) (acc : List Witness) (c : Contribution) : List Witness :=
  if acc.any (fun w => w.iface == c.provides && w.contrib ≤ c.id) then acc
  else acc.filter (·.iface != c.provides) ++ [⟨c.provides, c.id, r⟩]

/-- The witnesses round `r` adds. -/
def roundOf (cs : List Contribution) (ws : List Witness) (r : Nat) : List Witness :=
  (cs.filter (ready ws)).foldl (pick r) []

def solveLoop (cs : List Contribution) : Nat → Nat → List Witness → List Witness
  | 0, _, ws => ws
  | fuel + 1, r, ws =>
    match roundOf cs ws r with
    | [] => ws
    | new => solveLoop cs fuel (r + 1) (ws ++ new)

/-- The least fixpoint, with a witness per solved interface, in the order
established. Every productive round establishes an interface some
contribution provides, so `cs.length` rounds are enough. -/
def witnesses (cs : List Contribution) : List Witness :=
  solveLoop cs cs.length 0 []

def solved (cs : List Contribution) (i : Iface) : Bool :=
  established (witnesses cs) i

/-- A refutation of `i` is merged: a contribution of shape `i → ⊥`. -/
def refuted (cs : List Contribution) (i : Iface) : Bool :=
  cs.any fun c => c.provides == bottom && c.requires == [i]

/-- A plan is dead when something it requires is refuted. A refutation is
not a plan: it requires what it refutes. -/
def dead (cs : List Contribution) (c : Contribution) : Bool :=
  c.provides != bottom && c.requires.any (refuted cs)

def isOpen (cs : List Contribution) (ws : List Witness) (i : Iface) : Bool :=
  !established ws i && !refuted cs i

/-- A plan that can still lead to what it provides: nothing it requires is
refuted, and it does not require what it provides. One that does can be
applied only once that is solved some other way. -/
def live (cs : List Contribution) (c : Contribution) : Bool :=
  !dead cs c && !c.requires.contains c.provides

/-- If an interface is needed and open, everything a live plan for it
requires is needed. -/
def neededStep (cs : List Contribution) (ws : List Witness) (needed : List Iface) : List Iface :=
  let plans := cs.filter fun c =>
    needed.contains c.provides && isOpen cs ws c.provides && live cs c
  addNew needed (plans.flatMap (·.requires))

def neededLoop (cs : List Contribution) (ws : List Witness) : Nat → List Iface → List Iface
  | 0, n => n
  | fuel + 1, n =>
    let n' := neededStep cs ws n
    if n'.length == n.length then n else neededLoop cs ws fuel n'

/-- Roots are needed; the rest by `neededStep`. Each productive step adds an
interface some contribution requires. -/
def needed (roots : List Iface) (cs : List Contribution) (ws : List Witness) : List Iface :=
  neededLoop cs ws ((cs.map (·.requires.length)).foldl (· + ·) 0 + 1) (addNew [] roots)

structure Status where
  witnesses : List Witness
  /-- Interfaces with a merged refutation. -/
  refuted : List Iface
  /-- Ids of dead plans. -/
  dead : List Nat
  /-- The work list. -/
  open_ : List Iface
  /-- `⊥` is solved: the gate accepted something false. -/
  alarm : Bool
  solvedRoots : List Iface
  deriving Repr

def status (roots : List Iface) (cs : List Contribution) : Status :=
  let ws := witnesses cs
  { witnesses := ws
    refuted := addNew [] ((cs.filter fun c => c.provides == bottom && c.requires.length == 1).flatMap (·.requires))
    dead := (cs.filter (dead cs)).map (·.id)
    open_ := (needed roots cs ws).filter (isOpen cs ws)
    alarm := established ws bottom
    solvedRoots := roots.filter (established ws) }

/-- What an excision of `id` removes: it, and every contribution that imports
something removed. -/
def exciseLoop (cs : List Contribution) : Nat → List Nat → List Nat
  | 0, gone => gone
  | fuel + 1, gone =>
    let more := (cs.filter fun c => !gone.contains c.id && c.imports.any gone.contains).map (·.id)
    if more.isEmpty then gone else exciseLoop cs fuel (gone ++ more)

def exciseSet (cs : List Contribution) (id : Nat) : List Nat :=
  exciseLoop cs cs.length [id]

def excise (cs : List Contribution) (id : Nat) : List Contribution :=
  cs.filter fun c => !(exciseSet cs id).contains c.id

end Rave
