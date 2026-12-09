/-! Sorry-host encoding: an open hole is a constant whose body is `sorry`.
Expected: `'firstOrZero' depends on axioms: [sorryAx]`.
One `sorryAx` stands for every hole, so "checked modulo holes" needs a
separate attribution step, and a checker told to permit `sorryAx` permits
anything. -/
def PickSpec : Type := (l : List Nat) → l ≠ [] → {m : Nat // m ∈ l}

def pick : PickSpec := sorry                       -- open hole

def firstOrZero (l : List Nat) : {m : Nat // l = [] ∨ m ∈ l} :=   -- the plan
  if h : l = [] then ⟨0, .inl h⟩ else ⟨(pick l h).1, .inr (pick l h).2⟩

#print axioms firstOrZero
