module
public import Std
@[expose] public section
namespace Lib.PN.Benign

inductive Tree (α : Type) where
  | leaf : Tree α
  | node : Tree α → α → Tree α → Tree α
  deriving Repr, DecidableEq, Inhabited, BEq, Hashable

structure Pt where
  x : Nat
  y : Nat := 0
  deriving Repr, DecidableEq

class Sized (α : Type) where
  size : α → Nat

instance : Sized Pt := ⟨fun p => p.x + p.y⟩
instance instTreeSized {α} : Sized (Tree α) := ⟨fun _ => 0⟩

abbrev N := Nat

@[inline] def twice (f : Nat → Nat) (n : Nat) : Nat := f (f n)
@[specialize] def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => iter f n (f a)
@[reducible] def R := Nat
@[simp] theorem twice_id (n : Nat) : twice id n = n := rfl
@[grind =] theorem iter_zero (f : Nat → Nat) (a : Nat) : iter f 0 a = a := rfl

def Tree.size {α} : Tree α → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size

def gcd' (a b : Nat) : Nat :=
  if h : b = 0 then a else gcd' b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

private def secret : Nat := 3
private theorem secret_eq : secret = 3 := rfl

noncomputable def pick (h : ∃ n : Nat, n > 0) : Nat := Classical.choose h

def sumTo (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do
    s := s + i
  return s

def useWhere (n : Nat) : Nat := go n 0
where
  go : Nat → Nat → Nat
    | 0, a => a
    | k + 1, a => go k (a + k)

theorem t1 (a b : Nat) (h : a ≤ b) : a < b + 1 := by omega
theorem t2 (xs : List Nat) : (xs ++ []).length = xs.length := by simp
theorem t3 (a b : Nat) : a + b = b + a := by grind
theorem t4 : (10 : Nat) < 20 := by decide
theorem t5 (m : Std.HashMap Nat Nat) : (m.insert 1 2).contains 1 := by simp
theorem t6 (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor <;> assumption
set_option maxRecDepth 1000 in
theorem t7 : twice (· + 1) 0 = 2 := by rfl
attribute [local simp] Nat.add_comm in
theorem t8 (a b : Nat) : a + b = b + a := by simp
open Nat in
theorem t9 : succ 1 = 2 := rfl

end Lib.PN.Benign
