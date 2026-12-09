/-! Parametric encoding: plan, two fills, link.
Expected:
  firstOrZero : PickSpec → (l : List Nat) → { m // l = [] ∨ m ∈ l }
  'firstOrZero' does not depend on any axioms
  'linkedA' does not depend on any axioms
  1
  2
The plan is a closed, sorry-free term. Both fills coexist; the link step is
function application. -/
def PickSpec : Type := (l : List Nat) → l ≠ [] → {m : Nat // m ∈ l}

section
variable (pick : PickSpec)                          -- open hole
def firstOrZero (l : List Nat) : {m : Nat // l = [] ∨ m ∈ l} :=   -- the plan
  if h : l = [] then ⟨0, .inl h⟩ else ⟨(pick l h).1, .inr (pick l h).2⟩
end
#check @firstOrZero
#print axioms firstOrZero

def pickA : PickSpec := fun l h => ⟨l.head h, List.head_mem h⟩
def pickB : PickSpec := fun l h => ⟨l.getLast h, List.getLast_mem h⟩

def linkedA := firstOrZero pickA
def linkedB := firstOrZero pickB
#print axioms linkedA
#eval (linkedA [1, 2]).1
#eval (linkedB [1, 2]).1
