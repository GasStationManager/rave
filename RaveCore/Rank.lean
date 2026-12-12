import RaveCore.Status

/-!
# Ranking the work list

The project is an and-or graph: an interface is solved by any one fill or
plan for it, and a plan needs all it requires. Each interface gets a
number, an estimate of the work left to solve it, as in proof-number
search. The work list is then ordered by the least total work to a root
that each entry takes part in.

Advisory. The gate, the status and links read nothing of this.
-/

namespace Rave

/-- An amount of work. `none`: no finite amount is known. -/
abbrev Cost := Option Nat

def Cost.add : Cost → Cost → Cost
  | some a, some b => some (a + b)
  | _, _ => none

def Cost.min : Cost → Cost → Cost
  | some a, some b => some (Nat.min a b)
  | some a, none => some a
  | none, b => b

/-- `a ≤ b`, where `none` is above every amount. -/
def Cost.le : Cost → Cost → Bool
  | some a, some b => a ≤ b
  | _, none => true
  | none, some _ => false

/-- What moves the ranking and nothing else. -/
structure Guidance where
  /-- A maintainer's estimate of the work to solve an interface directly. -/
  estimates : List (Iface × Nat) := []
  /-- How many claims stand on an interface. -/
  claims : List (Iface × Nat) := []
  /-- What one standing claim adds to the direct work of an interface. -/
  penalty : Nat := 1
  deriving Repr

/-- The interfaces the roots and contributions speak of. -/
def ifacesIn (roots : List Iface) (cs : List Contribution) : List Iface :=
  (addNew (addNew [] roots) (cs.flatMap fun c => c.provides :: c.requires)).filter (· != bottom)

/-- The live plans for `i`: merged contributions that provide it from
something else, none of which is refuted. -/
def livePlans (cs : List Contribution) (i : Iface) : List Contribution :=
  cs.filter fun c => c.provides == i && !c.requires.isEmpty && live cs c

def claimsOn (g : Guidance) (i : Iface) : Nat :=
  (g.claims.lookup i).getD 0

/-- The work to solve `i` directly, without a plan: the estimate if there
is one, else one unit if `i` is among `leaves`, else not priced. Each
standing claim adds the penalty. -/
def direct (g : Guidance) (leaves : List Iface) (i : Iface) : Cost :=
  let base : Cost :=
    match g.estimates.lookup i with
    | some e => some (max e 1)
    | none => if leaves.contains i then some 1 else none
  base.map (· + g.penalty * claimsOn g i)

abbrev Numbers := List (Iface × Cost)

def numberOf (n : Numbers) (i : Iface) : Cost :=
  (n.lookup i).getD none

/-- The work a plan leaves: the sum over what it requires, each once. -/
def planCost (n : Numbers) (c : Contribution) : Cost :=
  (addNew [] c.requires).foldl (fun acc r => Cost.add acc (numberOf n r)) (some 0)

/-- The number of `i` given the numbers `n` of the others: nothing if it
is solved, none if it is refuted, else the least of solving it directly
and of each live plan. -/
def numberAt (cs : List Contribution) (ws : List Witness) (g : Guidance) (leaves : List Iface)
    (n : Numbers) (i : Iface) : Cost :=
  if established ws i then some 0
  else if refuted cs i then none
  else (livePlans cs i).foldl (fun acc c => Cost.min acc (planCost n c)) (direct g leaves i)

def numberLoop (cs : List Contribution) (ws : List Witness) (g : Guidance) (leaves is : List Iface) :
    Nat → Numbers → Numbers
  | 0, n => n
  | fuel + 1, n =>
    let n' := is.map fun i => (i, numberAt cs ws g leaves n i)
    if n' == n then n else numberLoop cs ws g leaves is fuel n'

/-- The numbers when `leaves` are the interfaces that can be solved
directly for one unit. Starting from "none known", each round lets a way of
solving be one plan deeper; a cheapest way never passes through the same
interface twice, so as many rounds as there are interfaces are enough. -/
def numbersWith (cs : List Contribution) (ws : List Witness) (g : Guidance) (leaves is : List Iface) :
    Numbers :=
  numberLoop cs ws g leaves is (is.length + 1) (is.map fun i => (i, none))

/-- What `i` waits for among `stuck`: the members its live plans require. -/
def stuckNext (cs : List Contribution) (stuck : List Iface) (i : Iface) : List Iface :=
  (addNew [] ((livePlans cs i).flatMap (·.requires))).filter stuck.contains

def waitLoop (next : Iface → List Iface) : Nat → List Iface → List Iface
  | 0, r => r
  | fuel + 1, r =>
    let r' := addNew r (r.flatMap next)
    if r'.length == r.length then r else waitLoop next fuel r'

/-- Everything reached from `i` in one step or more. -/
def waitsFor (next : Iface → List Iface) (bound : Nat) (i : Iface) : List Iface :=
  waitLoop next bound (addNew [] (next i))

/-- `i` is on a circle that leads nowhere else: it reaches itself, and
everything it reaches reaches it. -/
def closedCircle (cs : List Contribution) (stuck : List Iface) (i : Iface) : Bool :=
  let next := stuckNext cs stuck
  let r := waitsFor next stuck.length i
  r.contains i && r.all fun x => (waitsFor next stuck.length x).contains i

def leavesLoop (cs : List Contribution) (ws : List Witness) (g : Guidance) (is : List Iface) :
    Nat → List Iface → List Iface
  | 0, leaves => leaves
  | fuel + 1, leaves =>
    let n := numbersWith cs ws g leaves is
    let stuck := is.filter fun i => isOpen cs ws i && (numberOf n i).isNone
    match stuck.filter (closedCircle cs stuck) with
    | [] => leaves
    | more => leavesLoop cs ws g is fuel (leaves ++ more)

/-- The interfaces solved directly for one unit, unless an estimate says
otherwise. First the open ones without a live plan. An interface with a
plan is ranked through its plans; but plans can go in a circle, each
waiting for the other, and then no number reaches the interfaces on it.
Those on a circle that leads nowhere else are taken for leaves too, and
this is repeated until every open interface has a number. -/
def leavesOf (roots : List Iface) (cs : List Contribution) (g : Guidance) : List Iface :=
  let ws := witnesses cs
  let is := ifacesIn roots cs
  leavesLoop cs ws g is is.length (is.filter fun i => isOpen cs ws i && (livePlans cs i).isEmpty)

def numbers (roots : List Iface) (cs : List Contribution) (g : Guidance) : Numbers :=
  numbersWith cs (witnesses cs) g (leavesOf roots cs g) (ifacesIn roots cs)

/-- The work a plan leaves besides `r`. -/
def restOf (n : Numbers) (c : Contribution) (r : Iface) : Cost :=
  (addNew [] c.requires).foldl (fun acc x => if x == r then acc else Cost.add acc (numberOf n x)) (some 0)

/-- The context of `r` given the contexts `k`: nothing for an open root,
else the least, over the live plans that require it for an open interface,
of that interface's context and the rest of the plan. -/
def contextAt (roots : List Iface) (cs : List Contribution) (ws : List Witness) (n k : Numbers)
    (r : Iface) : Cost :=
  let start : Cost := if roots.contains r && isOpen cs ws r then some 0 else none
  cs.foldl (fun acc c =>
    if c.requires.contains r && c.provides != bottom && isOpen cs ws c.provides && live cs c then
      Cost.min acc (Cost.add (numberOf k c.provides) (restOf n c r))
    else acc) start

def contextLoop (roots : List Iface) (cs : List Contribution) (ws : List Witness) (n : Numbers)
    (is : List Iface) : Nat → Numbers → Numbers
  | 0, k => k
  | fuel + 1, k =>
    let k' := is.map fun r => (r, contextAt roots cs ws n k r)
    if k' == k then k else contextLoop roots cs ws n is fuel k'

/-- For each interface, the work besides its own that the cheapest way to
some root through it takes. -/
def contexts (roots : List Iface) (cs : List Contribution) (n : Numbers) : Numbers :=
  let is := ifacesIn roots cs
  contextLoop roots cs (witnesses cs) n is (is.length + 1) (is.map fun i => (i, none))

/-- An entry of the ranked work list. -/
structure Entry where
  iface : Iface
  /-- The work left to solve it, by the cheapest way known. -/
  number : Cost
  /-- The work to solve it directly, where that is priced. -/
  direct : Cost
  /-- The least total work to a root, over the ways that solve this
  interface directly. -/
  score : Cost
  claims : Nat
  /-- The live plan that gives the number, when a plan does. -/
  via : Option Nat
  deriving Repr, BEq

def entryOf (cs : List Contribution) (g : Guidance) (leaves : List Iface) (n k : Numbers)
    (i : Iface) : Entry :=
  let d := direct g leaves i
  let number := numberOf n i
  { iface := i, number, direct := d, score := Cost.add (numberOf k i) d, claims := claimsOn g i
    via := if number.isNone || number == d then none
           else ((livePlans cs i).find? fun c => planCost n c == number).map (·.id) }

/-- Lower score first, where no score is last; then fewer standing claims. -/
def before (a b : Entry) : Bool :=
  if a.score == b.score then a.claims ≤ b.claims else Cost.le a.score b.score

def insertEntry (e : Entry) : List Entry → List Entry
  | [] => [e]
  | x :: xs => if before e x then e :: x :: xs else x :: insertEntry e xs

/-- The work list, ranked. Entries that compare equal keep the order the
work list has them in. -/
def rank (roots : List Iface) (cs : List Contribution) (g : Guidance) : List Entry :=
  let leaves := leavesOf roots cs g
  let n := numbers roots cs g
  let k := contexts roots cs n
  ((status roots cs).open_.map (entryOf cs g leaves n k)).foldr insertEntry []

end Rave
