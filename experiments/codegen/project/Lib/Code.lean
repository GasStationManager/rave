module
public section
@[expose] section

structure Acct where
  id : Nat
  bal : Nat
deriving Repr, DecidableEq

inductive Tree where
  | leaf
  | node (l : Tree) (v : Nat) (r : Tree)
deriving Repr

def Tree.sum : Tree → Nat
  | .leaf => 0
  | .node l v r => l.sum + v + r.sum

def Tree.insert (t : Tree) (x : Nat) : Tree :=
  match t with
  | .leaf => .node .leaf x .leaf
  | .node l v r => if x < v then .node (l.insert x) v r else .node l v (r.insert x)

def gcd' (a b : Nat) : Nat :=
  if _h : b = 0 then a else gcd' b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

mutual
  def isEven : Nat → Bool
    | 0 => true
    | n + 1 => isOdd n
  def isOdd : Nat → Bool
    | 0 => false
    | n + 1 => isEven n
end

def withdraw (a : Acct) (n : Nat) : Except String Acct :=
  if n ≤ a.bal then .ok { a with bal := a.bal - n } else .error s!"insufficient funds {a.bal}"

def payAll (a : Acct) (ns : List Nat) : Except String Acct := do
  let mut a := a
  for n in ns do
    a ← withdraw a n
  return a

class Shape (α : Type) where
  area : α → Nat
instance : Shape Acct := ⟨fun a => a.bal * 2⟩
def twice [Shape α] (x : α) : Nat := Shape.area x + Shape.area x

def counter : StateM Nat Nat := do
  modify (· + 5)
  let s ← get
  return s * 2

theorem gcd'_zero (a : Nat) : gcd' a 0 = a := by unfold gcd'; simp

def report : List String :=
  [ toString ((Tree.leaf.insert 3 |>.insert 1 |>.insert 7).sum)
  , toString (gcd' 84 36)
  , toString (isEven 10, isOdd 10)
  , toString (repr (payAll ⟨1, 10⟩ [3, 3]))
  , toString (repr (payAll ⟨1, 10⟩ [3, 9]))
  , toString (twice (⟨1, 4⟩ : Acct))
  , toString (counter.run 1)
  , toString (decide ((⟨1, 2⟩ : Acct) = ⟨1, 2⟩)) ]
