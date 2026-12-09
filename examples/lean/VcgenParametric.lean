import Std.WP
import Std.Tactic.Do
open Std.WP
set_option experimental.vcgen true

/-! Spec-lemma style (a program plus its Hoare triple) in the parametric
encoding: vibe's `Examples/Vcgen/PayAll.lean`, with `withdraw` abstract.
Expected:
  plan : WithdrawSpec → PayAllSpec
  'plan' depends on axioms: [propext, Classical.choice, Quot.sound]
  'linked' depends on axioms: [propext, Classical.choice, Quot.sound]
  "ok 4"
  "err insufficient funds 7"
`@[spec]` is a global attribute and does not apply to a variable, so the proof
names the spec: `vcgen [payAll, W.spec]`. Without it vcgen reports
"No spec found for program W.withdraw". -/
/-- INTERFACE: a program together with its Hoare-triple spec. -/
structure WithdrawSpec where
  withdraw : Nat → EStateM String Nat Unit
  spec : ∀ amt b : Nat,
    ⦃ fun s => s = b ⦄ withdraw amt
    ⦃ fun _ s' => amt ≤ b ∧ s' = b - amt; fun _ s' => b < amt ∧ s' = b ⦄

structure PayAllSpec where
  payAll : List Nat → EStateM String Nat Unit
  spec : ∀ (xs : List Nat) (b : Nat), xs.sum ≤ b →
    ⦃ fun s => s = b ⦄ payAll xs ⦃ fun _ s' => s' = b - xs.sum; fun _ _ => False ⦄

-- PLAN: PayAllSpec from WithdrawSpec
section
variable (W : WithdrawSpec)
def payAll (xs : List Nat) : EStateM String Nat Unit := do
  for x in xs do
    W.withdraw x

theorem payAll_spec (xs : List Nat) (b : Nat) (h : xs.sum ≤ b) :
    ⦃ fun s => s = b ⦄ payAll W xs ⦃ fun _ s' => s' = b - xs.sum; fun _ _ => False ⦄ := by
  vcgen [payAll, W.spec] invariants
  · fun pre _ _ s => s = b - pre.sum
  with finish

def plan : PayAllSpec := ⟨payAll W, payAll_spec W⟩
end
#check @plan
#print axioms plan

-- FILL of WithdrawSpec
def withdrawImpl (amt : Nat) : EStateM String Nat Unit := do
  let b ← get
  if amt ≤ b then set (b - amt) else throw "insufficient funds"
theorem withdrawImpl_spec (amt b : Nat) :
    ⦃ fun s => s = b ⦄ withdrawImpl amt
    ⦃ fun _ s' => amt ≤ b ∧ s' = b - amt; fun _ s' => b < amt ∧ s' = b ⦄ := by
  vcgen [withdrawImpl] with finish
def fill : WithdrawSpec := ⟨withdrawImpl, withdrawImpl_spec⟩

-- LINK
def linked : PayAllSpec := plan fill
#print axioms linked
#eval match (linked.payAll [1,2,3]).run 10 with | .ok _ s => s!"ok {s}" | .error e s => s!"err {e} {s}"
#eval match (linked.payAll [1,2,30]).run 10 with | .ok _ s => s!"ok {s}" | .error e s => s!"err {e} {s}"
