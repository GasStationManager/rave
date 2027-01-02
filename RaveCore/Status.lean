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

/-- `c` can establish something new: its composition is proved, all it
requires is established, and what it provides is not. A Djinn plan whose
composition proof is still pending stays unready even after its children
are solved. -/
def ready (ws : List Witness) (c : Contribution) : Bool :=
  c.composition == .proved && !established ws c.provides && c.requires.all (established ws)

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

/-- What is established when `assumed` are taken as met: the least fixpoint
from them. An assumed interface has a witness of round 0 that names no
contribution. -/
def witnessesFrom (cs : List Contribution) (assumed : List Iface) : List Witness :=
  solveLoop cs cs.length 1 ((addNew [] assumed).map fun i => ⟨i, 0, 0⟩)

/-- `i` cannot be met: `⊥` follows from it and the merged contributions. A
merged `i → ⊥` is the shortest case. A refutation of something that
follows from `i` is another: with `i → r` and `r → ⊥` merged, `i` is
refuted. The composed term is not built or checked as one; each step is a
contribution the gate checked. -/
def refuted (cs : List Contribution) (i : Iface) : Bool :=
  established (witnessesFrom cs [i]) bottom

/-- The contributions a derivation uses, following witnesses back from the
interfaces in the list. -/
def usedLoop (cs : List Contribution) (ws : List Witness) :
    Nat → List Iface → List Iface → List Nat → List Nat
  | 0, _, _, acc => acc
  | _ + 1, [], _, acc => acc
  | fuel + 1, i :: todo, seen, acc =>
    if seen.contains i then usedLoop cs ws fuel todo seen acc
    else
      match ws.find? (·.iface == i) with
      | some w =>
        match (if w.round == 0 then none else cs.find? fun c => c.id == w.contrib && c.provides == i) with
        | some c => usedLoop cs ws fuel (todo ++ c.requires) (i :: seen) (addNew acc [c.id])
        | none => usedLoop cs ws fuel todo (i :: seen) acc
      | none => usedLoop cs ws fuel todo (i :: seen) acc

/-- How `i` is refuted: the contributions that lead from it to `⊥`, the
one that provides `⊥` first. Empty if it is not refuted. -/
def refutation (cs : List Contribution) (i : Iface) : List Nat :=
  let ws := witnessesFrom cs [i]
  if established ws bottom then
    usedLoop cs ws ((cs.map (·.requires.length + 2)).foldl (· + ·) 2) [bottom] [] []
  else []

/-- What the status is worked out from, computed once. -/
structure Facts where
  ws : List Witness
  /-- `⊥` is solved. Then everything is refuted. -/
  alarm : Bool
  /-- Without an alarm, the refuted interfaces. -/
  refuted : List Iface
  deriving Repr

def towardLoop (cs : List Contribution) : Nat → List Iface → List Iface
  | 0, s => s
  | fuel + 1, s =>
    let s' := addNew s ((cs.filter fun c => s.contains c.provides).flatMap (·.requires))
    if s'.length == s.length then s else towardLoop cs fuel s'

/-- The interfaces from which some chain of contributions leads to `⊥`,
whatever else the chain needs. Only these can be refuted, short of an
alarm; where nothing provides `⊥`, there are none. -/
def towardBottom (cs : List Contribution) : List Iface :=
  towardLoop cs ((cs.map (·.requires.length)).foldl (· + ·) 0 + 1) [bottom]

def facts (cs : List Contribution) : Facts :=
  let ws := witnesses cs
  let alarm := established ws bottom
  { ws, alarm
    refuted := if alarm then [] else (towardBottom cs).filter (refuted cs) }

/-- `refuted`, read off the facts. An interface no contribution speaks of
is refuted only if everything is. -/
def Facts.isRefuted (f : Facts) (i : Iface) : Bool :=
  i == bottom || f.alarm || f.refuted.contains i

/-- A plan is dead when something it requires is refuted. A refutation is
not a plan: it requires what it refutes. -/
def dead (f : Facts) (c : Contribution) : Bool :=
  c.provides != bottom && c.requires.any f.isRefuted

def isOpen (f : Facts) (i : Iface) : Bool :=
  !established f.ws i && !f.isRefuted i

/-- A plan that can still lead to what it provides: nothing it requires is
refuted, and it does not require what it provides. One that does can be
applied only once that is solved some other way. -/
def live (f : Facts) (c : Contribution) : Bool :=
  c.composition != .retired && !dead f c && !c.requires.contains c.provides

/-- If an interface is needed and open, everything a live plan for it
requires is needed. -/
def neededStep (cs : List Contribution) (f : Facts) (needed : List Iface) : List Iface :=
  let plans := cs.filter fun c =>
    needed.contains c.provides && isOpen f c.provides && live f c
  addNew needed (plans.flatMap (·.requires))

def neededLoop (cs : List Contribution) (f : Facts) : Nat → List Iface → List Iface
  | 0, n => n
  | fuel + 1, n =>
    let n' := neededStep cs f n
    if n'.length == n.length then n else neededLoop cs f fuel n'

/-- Roots are needed; the rest by `neededStep`. Each productive step adds an
interface some contribution requires. -/
def needed (roots : List Iface) (cs : List Contribution) (f : Facts) : List Iface :=
  neededLoop cs f ((cs.map (·.requires.length)).foldl (· + ·) 0 + 1) (addNew [] roots)

structure Status where
  witnesses : List Witness
  /-- The refuted interfaces among the roots and those the contributions
  speak of. -/
  refuted : List Iface
  /-- For each, the contributions that lead from it to `⊥`. Not worked out
  under an alarm, where everything is refuted and it would say nothing. -/
  refutations : List (Iface × List Nat)
  /-- Ids of dead plans. -/
  dead : List Nat
  /-- The work list. -/
  open_ : List Iface
  /-- `⊥` is solved: the gate accepted something false. -/
  alarm : Bool
  solvedRoots : List Iface
  /-- Plans whose parent is still open, whose children are solved, and
  whose composition proof is still owed. The parent is not solved until
  that proof is a merged, proved contribution. -/
  compositionPending : List Nat
  deriving Repr

def status (roots : List Iface) (cs : List Contribution) : Status :=
  let f := facts cs
  let ws := f.ws
  let refuted := ((addNew (addNew [] roots) (cs.flatMap fun c => c.provides :: c.requires)).filter
    (· != bottom)).filter f.isRefuted
  { witnesses := ws
    refuted
    refutations := if f.alarm then [] else refuted.map fun i => (i, refutation cs i)
    dead := (cs.filter (dead f)).map (·.id)
    open_ := (needed roots cs f).filter (isOpen f)
    alarm := f.alarm
    solvedRoots := roots.filter (established ws)
    compositionPending := (cs.filter fun c =>
      c.composition == .pending && !established ws c.provides &&
        c.requires.all (established ws)).map (·.id) }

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
