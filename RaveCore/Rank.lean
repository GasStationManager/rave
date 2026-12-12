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
  /-- A maintainer's figure for the work to refute an interface directly.
  Small means doubtful. -/
  doubts : List (Iface × Nat) := []
  /-- How many claims on an interface came to nothing. -/
  dropped : List (Iface × Nat) := []
  /-- How many contributors looked for a refutation of an interface and
  found none. -/
  looks : List (Iface × Nat) := []
  deriving Repr

/-- The interfaces the roots and contributions speak of. -/
def ifacesIn (roots : List Iface) (cs : List Contribution) : List Iface :=
  (addNew (addNew [] roots) (cs.flatMap fun c => c.provides :: c.requires)).filter (· != bottom)

/-- The live plans for `i`: merged contributions that provide it from
something else, none of which is refuted. -/
def livePlans (cs : List Contribution) (f : Facts) (i : Iface) : List Contribution :=
  cs.filter fun c => c.provides == i && !c.requires.isEmpty && live f c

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
def numberAt (cs : List Contribution) (f : Facts) (g : Guidance) (leaves : List Iface)
    (n : Numbers) (i : Iface) : Cost :=
  if established f.ws i then some 0
  else if f.isRefuted i then none
  else (livePlans cs f i).foldl (fun acc c => Cost.min acc (planCost n c)) (direct g leaves i)

def numberLoop (cs : List Contribution) (f : Facts) (g : Guidance) (leaves is : List Iface) :
    Nat → Numbers → Numbers
  | 0, n => n
  | fuel + 1, n =>
    let n' := is.map fun i => (i, numberAt cs f g leaves n i)
    if n' == n then n else numberLoop cs f g leaves is fuel n'

/-- The numbers when `leaves` are the interfaces that can be solved
directly for one unit. Starting from "none known", each round lets a way of
solving be one plan deeper; a cheapest way never passes through the same
interface twice, so as many rounds as there are interfaces are enough. -/
def numbersWith (cs : List Contribution) (f : Facts) (g : Guidance) (leaves is : List Iface) :
    Numbers :=
  numberLoop cs f g leaves is (is.length + 1) (is.map fun i => (i, none))

/-- What `i` waits for among `stuck`: the members its live plans require. -/
def stuckNext (cs : List Contribution) (f : Facts) (stuck : List Iface) (i : Iface) : List Iface :=
  (addNew [] ((livePlans cs f i).flatMap (·.requires))).filter stuck.contains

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
def closedCircle (cs : List Contribution) (f : Facts) (stuck : List Iface) (i : Iface) : Bool :=
  let next := stuckNext cs f stuck
  let r := waitsFor next stuck.length i
  r.contains i && r.all fun x => (waitsFor next stuck.length x).contains i

def leavesLoop (cs : List Contribution) (f : Facts) (g : Guidance) (is : List Iface) :
    Nat → List Iface → List Iface
  | 0, leaves => leaves
  | fuel + 1, leaves =>
    let n := numbersWith cs f g leaves is
    let stuck := is.filter fun i => isOpen f i && (numberOf n i).isNone
    match stuck.filter (closedCircle cs f stuck) with
    | [] => leaves
    | more => leavesLoop cs f g is fuel (leaves ++ more)

/-- The interfaces solved directly for one unit, unless an estimate says
otherwise. First the open ones without a live plan. An interface with a
plan is ranked through its plans; but plans can go in a circle, each
waiting for the other, and then no number reaches the interfaces on it.
Those on a circle that leads nowhere else are taken for leaves too, and
this is repeated until every open interface has a number. -/
def leavesOf (roots : List Iface) (cs : List Contribution) (g : Guidance) : List Iface :=
  let f := facts cs
  let is := ifacesIn roots cs
  leavesLoop cs f g is is.length (is.filter fun i => isOpen f i && (livePlans cs f i).isEmpty)

def numbers (roots : List Iface) (cs : List Contribution) (g : Guidance) : Numbers :=
  numbersWith cs (facts cs) g (leavesOf roots cs g) (ifacesIn roots cs)

/-- The work a plan leaves besides `r`. -/
def restOf (n : Numbers) (c : Contribution) (r : Iface) : Cost :=
  (addNew [] c.requires).foldl (fun acc x => if x == r then acc else Cost.add acc (numberOf n x)) (some 0)

/-- The context of `r` given the contexts `k`: nothing for an open root,
else the least, over the live plans that require it for an open interface,
of that interface's context and the rest of the plan. -/
def contextAt (roots : List Iface) (cs : List Contribution) (f : Facts) (n k : Numbers)
    (r : Iface) : Cost :=
  let start : Cost := if roots.contains r && isOpen f r then some 0 else none
  cs.foldl (fun acc c =>
    if c.requires.contains r && c.provides != bottom && isOpen f c.provides && live f c then
      Cost.min acc (Cost.add (numberOf k c.provides) (restOf n c r))
    else acc) start

def contextLoop (roots : List Iface) (cs : List Contribution) (f : Facts) (n : Numbers)
    (is : List Iface) : Nat → Numbers → Numbers
  | 0, k => k
  | fuel + 1, k =>
    let k' := is.map fun r => (r, contextAt roots cs f n k r)
    if k' == k then k else contextLoop roots cs f n is fuel k'

/-- For each interface, the work besides its own that the cheapest way to
some root through it takes. -/
def contexts (roots : List Iface) (cs : List Contribution) (n : Numbers) : Numbers :=
  let is := ifacesIn roots cs
  contextLoop roots cs (facts cs) n is (is.length + 1) (is.map fun i => (i, none))

/-! ## Doubt

The second number of proof-number search, for the other question: how much
work would it take to refute an interface. Small means doubtful. It is a
guess from what is recorded, it speaks only of the ways found so far, and
it orders lists and does nothing else. -/

/-- What is assumed of an interface nothing is known about. -/
def doubtBase : Nat := 3

/-- The work to refute `i` directly: the maintainer's figure if there is
one; else the base, one more for each contributor who looked and found
nothing, one less for each claim that came to nothing, and at least one. -/
def doubtDirect (g : Guidance) (i : Iface) : Nat :=
  match g.doubts.lookup i with
  | some d => max d 1
  | none => max (doubtBase + (g.looks.lookup i).getD 0 - (g.dropped.lookup i).getD 0) 1

/-- A way to refute `i` other than directly: a merged contribution that
needs `i` for an interface. Refute that interface and solve the rest of
what the contribution needs, and `i` is refuted (`refuted_back_stmt`). -/
def doubtStep (c : Contribution) (i : Iface) : Bool :=
  c.requires.contains i && c.provides != bottom && c.provides != i

/-- The doubt number of `i` given the proof numbers `n` and the doubt
numbers `d` of the others: nothing left if it is refuted, none if it is
solved, else the least of refuting it directly and of each step. -/
def doubtAt (cs : List Contribution) (f : Facts) (g : Guidance) (n d : Numbers) (i : Iface) : Cost :=
  if f.isRefuted i then some 0
  else if established f.ws i then none
  else cs.foldl (fun acc c =>
    if doubtStep c i then Cost.min acc (Cost.add (numberOf d c.provides) (restOf n c i)) else acc)
    (some (doubtDirect g i))

def doubtLoop (cs : List Contribution) (f : Facts) (g : Guidance) (n : Numbers) (is : List Iface) :
    Nat → Numbers → Numbers
  | 0, d => d
  | fuel + 1, d =>
    let d' := is.map fun i => (i, doubtAt cs f g n d i)
    if d' == d then d else doubtLoop cs f g n is fuel d'

/-- A doubt number per interface. A cheapest way passes through no
interface twice, so as many rounds as there are interfaces are enough. -/
def doubtNumbers (roots : List Iface) (cs : List Contribution) (g : Guidance) : Numbers :=
  let is := ifacesIn roots cs
  doubtLoop cs (facts cs) g (numbers roots cs g) is (is.length + 1) (is.map fun i => (i, none))

/-- Where the doubt number of `i` comes from, one step on: the interfaces
that follow from `i` by a step whose cost is that number, and that are not
refuted already. -/
def doubtNext (cs : List Contribution) (n d : Numbers) (i : Iface) : List Iface :=
  match numberOf d i with
  | some k =>
    (cs.filter fun c => doubtStep c i && numberOf d c.provides != some 0 &&
      Cost.add (numberOf d c.provides) (restOf n c i) == some k).map (·.provides)
  | none => []

def targetLoop (cs : List Contribution) (g : Guidance) (n d : Numbers) :
    Nat → List Iface → List Iface → Option Iface
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | fuel + 1, x :: todo, seen =>
    if seen.contains x then targetLoop cs g n d fuel todo seen
    else if numberOf d x == some (doubtDirect g x) then some x
    else targetLoop cs g n d fuel (todo ++ doubtNext cs n d x) (x :: seen)

/-- Where to look: the nearest interface, following such steps from `i`,
whose number is that of refuting it directly. `i` itself if there is none:
then the way to refute `i` is to solve something. -/
def doubtTarget (cs : List Contribution) (g : Guidance) (n d : Numbers) (bound : Nat) (i : Iface) : Iface :=
  (targetLoop cs g n d ((cs.length + 1) * (bound + 1)) [i] []).getD i

/-- The work on other requirements that a refutation of `i` would show
to be for nothing: over the live plans that need `i` for an open
interface, what else each needs. -/
def damage (cs : List Contribution) (f : Facts) (n : Numbers) (i : Iface) : Nat :=
  cs.foldl (fun acc c =>
    if c.requires.contains i && c.provides != bottom && isOpen f c.provides && live f c then
      acc + (restOf n c i).getD 0
    else acc) 0

/-- An entry of the list for refuters. -/
structure Doubt where
  iface : Iface
  number : Cost
  /-- The interface to refute directly: `iface`, or something that follows
  from it. -/
  target : Iface
  damage : Nat
  deriving Repr, BEq

/-- More doubtful first; then where a refutation would spare more work. -/
def Doubt.before (a b : Doubt) : Bool :=
  if a.number == b.number then b.damage ≤ a.damage else Cost.le a.number b.number

def insertDoubt (e : Doubt) : List Doubt → List Doubt
  | [] => [e]
  | x :: xs => if e.before x then e :: x :: xs else x :: insertDoubt e xs

/-- The work list in the order to test it for refutations. -/
def doubtful (roots : List Iface) (cs : List Contribution) (g : Guidance) : List Doubt :=
  let f := facts cs
  let n := numbers roots cs g
  let d := doubtNumbers roots cs g
  let fuel := (ifacesIn roots cs).length
  ((status roots cs).open_.map fun i =>
    ({ iface := i, number := numberOf d i, target := doubtTarget cs g n d fuel i
       damage := damage cs f n i } : Doubt)).foldr insertDoubt []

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
  /-- The doubt number. -/
  doubt : Cost
  deriving Repr, BEq

def entryOf (cs : List Contribution) (f : Facts) (g : Guidance) (leaves : List Iface) (n k dn : Numbers)
    (i : Iface) : Entry :=
  let d := direct g leaves i
  let number := numberOf n i
  { iface := i, number, direct := d, score := Cost.add (numberOf k i) d, claims := claimsOn g i
    doubt := numberOf dn i
    via := if number.isNone || number == d then none
           else ((livePlans cs f i).find? fun c => planCost n c == number).map (·.id) }

/-- Lower score first, where no score is last; then fewer standing claims;
then the less doubtful, where the work is less likely to be for nothing. -/
def before (a b : Entry) : Bool :=
  if a.score == b.score then
    if a.claims == b.claims then Cost.le b.doubt a.doubt else a.claims ≤ b.claims
  else Cost.le a.score b.score

def insertEntry (e : Entry) : List Entry → List Entry
  | [] => [e]
  | x :: xs => if before e x then e :: x :: xs else x :: insertEntry e xs

/-- The work list, ranked. Entries that compare equal keep the order the
work list has them in. -/
def rank (roots : List Iface) (cs : List Contribution) (g : Guidance) : List Entry :=
  let leaves := leavesOf roots cs g
  let n := numbers roots cs g
  let k := contexts roots cs n
  let d := doubtNumbers roots cs g
  ((status roots cs).open_.map (entryOf cs (facts cs) g leaves n k d)).foldr insertEntry []

end Rave
