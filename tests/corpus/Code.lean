module
public import Std

@[expose] public section
namespace Lib.PN.Code

structure Acct where
  id : Nat
  bal : Nat
deriving Repr, DecidableEq, BEq, Hashable, Inhabited

inductive Tree (α : Type) where
  | leaf : Tree α
  | node : Tree α → α → Tree α → Tree α
deriving Repr, DecidableEq, BEq, Hashable, Inhabited

inductive Color where
  | red | green | blue | black | white
deriving Repr, DecidableEq, Ord, Inhabited

inductive Expr where
  | num (n : Int)
  | var (x : String)
  | add (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)
  | ite (c a b : Expr)
deriving Repr, BEq

/-- A nested inductive type. -/
inductive Rose where
  | mk (v : Nat) (kids : List Rose)

inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)

def Tree.sum : Tree Nat → Nat
  | .leaf => 0
  | .node l v r => l.sum + v + r.sum

def Tree.insert (t : Tree Nat) (x : Nat) : Tree Nat :=
  match t with
  | .leaf => .node .leaf x .leaf
  | .node l v r => if x < v then .node (l.insert x) v r else .node l v (r.insert x)

def Tree.toList : Tree α → List α
  | .leaf => []
  | .node l v r => l.toList ++ v :: r.toList

/-- A match with a catch-all: a sparse case split. -/
def Color.warm : Color → Bool
  | .red => true
  | _ => false

def Color.next : Color → Color
  | .red => .green | .green => .blue | .blue => .black | .black => .white | .white => .red

def Expr.eval (env : String → Int) : Expr → Int
  | .num n => n
  | .var x => env x
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env
  | .neg a => - a.eval env
  | .ite c a b => if c.eval env != 0 then a.eval env else b.eval env

def Expr.simp : Expr → Expr
  | .add (.num 0) b => b.simp
  | .add a (.num 0) => a.simp
  | .mul (.num 1) b => b.simp
  | .mul (.num 0) _ => .num 0
  | .add a b => .add a.simp b.simp
  | .mul a b => .mul a.simp b.simp
  | .neg (.neg a) => a.simp
  | e => e

mutual
  def Rose.size : Rose → Nat
    | .mk _ kids => 1 + sizeAll kids
  def sizeAll : List Rose → Nat
    | [] => 0
    | r :: rs => r.size + sizeAll rs
end

def Vec.toList : Vec α n → List α
  | .nil => []
  | .cons a v => a :: v.toList

def Vec.head : Vec α (n + 1) → α
  | .cons a _ => a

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
  name : α → String := fun _ => "shape"
instance : Shape Acct := ⟨fun a => a.bal * 2, fun _ => "acct"⟩
instance : Shape Color where
  area c := if c.warm then 1 else 0
def twice [Shape α] (x : α) : String := s!"{Shape.name x} {Shape.area x + Shape.area x}"

def counter : StateM Nat Nat := do
  modify (· + 5)
  let s ← get
  return s * 2

def collatz (n fuel : Nat) : Nat := go n fuel 0
where
  go (n fuel acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | fuel + 1 => if n ≤ 1 then acc else go (if n % 2 == 0 then n / 2 else 3 * n + 1) fuel (acc + 1)

def sieve (n : Nat) : Array Nat := Id.run do
  let mut marks := Array.replicate (n + 1) true
  let mut out := #[]
  for i in [2:n+1] do
    if marks[i]! then
      out := out.push i
      let mut j := i * i
      while j ≤ n do
        marks := marks.set! j false
        j := j + i
  return out

def wordCount (s : String) : List (String × Nat) :=
  let m : Std.HashMap String Nat :=
    (s.splitOn " ").foldl (fun m w => m.insert w (m.getD w 0 + 1)) {}
  m.toList.mergeSort (fun a b => a.1 ≤ b.1)

def classify (n : Nat) (s : String) : String :=
  match n, s with
  | 0, _ => "zero"
  | 1, "one" => "one!"
  | n + 2, "big" => s!"big {n}"
  | _, _ => "other"

def firstBig? (xs : List Nat) : Option Nat := do
  let x ← xs.find? (· > 10)
  if let some y := xs.head? then pure (x + y) else none

def bits (x : UInt8) : String :=
  String.ofList ((List.range 8).reverse.map fun i => if (x >>> i.toUInt8) &&& 1 == 1 then '1' else '0')

def fin3 (i : Fin 3) : String :=
  match i with
  | 0 => "a" | 1 => "b" | 2 => "c"

def safeDiv (a b : Nat) : ExceptT String (StateM Nat) Nat := do
  modify (· + 1)
  if b == 0 then throw "div by zero" else pure (a / b)

theorem gcd'_zero (a : Nat) : gcd' a 0 = a := by unfold gcd'; simp
theorem insert_ne_leaf (t : Tree Nat) (x : Nat) : t.insert x ≠ .leaf := by
  cases t <;> simp [Tree.insert] <;> split <;> simp

def report (args : List String) : List String :=
  let t := (Tree.leaf.insert 3 |>.insert 1 |>.insert 7 |>.insert 5)
  let e := Expr.add (.num 0) (.mul (.num 1) (.ite (.var "x") (.neg (.neg (.num 7))) (.num 2)))
  [ s!"args {args}"
  , s!"tree {t.sum} {t.toList} {repr t} {decide (t = t.insert 9)} {t == t} {hash t != hash (t.insert 2)}"
  , s!"color {Color.red.warm} {Color.blue.warm} {repr Color.white.next} {repr (compare Color.red Color.blue)} {decide (Color.red = Color.green)}"
  , s!"expr {e.eval (fun _ => 1)} {e.eval (fun _ => 0)} {repr e.simp} {e.simp == e}"
  , s!"rose {(Rose.mk 1 [.mk 2 [], .mk 3 [.mk 4 []]]).size}"
  , s!"vec {(Vec.cons 1 (.cons 2 .nil)).toList} {(Vec.cons 5 Vec.nil).head}"
  , s!"gcd {gcd' 84 36} {gcd' 17 5}"
  , s!"parity {isEven 10} {isOdd 10} {isEven 7}"
  , s!"pay {repr (payAll ⟨1, 10⟩ [3, 3])} {repr (payAll ⟨1, 10⟩ [3, 9])}"
  , s!"shape {twice (⟨1, 4⟩ : Acct)} {twice Color.red} {twice Color.blue}"
  , s!"state {counter.run 1}"
  , s!"collatz {collatz 27 1000} {collatz 1 5}"
  , s!"sieve {sieve 50}"
  , s!"words {wordCount "a b a c b a"}"
  , s!"classify {classify 0 "x"} {classify 1 "one"} {classify 7 "big"} {classify 7 "small"}"
  , s!"option {firstBig? [1, 20, 30]} {firstBig? [1, 2]} {firstBig? []}"
  , s!"bits {bits 5} {bits 200}"
  , s!"fin {fin3 0}{fin3 1}{fin3 2}"
  , s!"div {(safeDiv 7 2).run.run 0} {(safeDiv 7 0).run.run 3}"
  , s!"acct {decide ((⟨1, 2⟩ : Acct) = ⟨1, 2⟩)} {(⟨1, 2⟩ : Acct) == ⟨1, 3⟩} {repr (default : Acct)}"
  , s!"nums {(2 : Nat) ^ 100} {(-7 : Int) / 2} {(-7 : Int) % 2} {(255 : UInt8) + 1} {(3.5 : Float) * 2} {'a'.toNat} {"héllo".length}" ]

end Lib.PN.Code
