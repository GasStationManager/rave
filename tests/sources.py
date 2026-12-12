"""Lean sources the scripted contributors offer. `@N@` is the number of the
pull request carrying the file; other `@X@` name earlier pull requests."""

from pathlib import Path

HERE = Path(__file__).parent


def fill_in(text: str, n: int, **refs: int) -> str:
    text = text.replace("@N@", str(n))
    for k, v in refs.items():
        text = text.replace(f"@{k}@", str(v))
    assert "@" not in text.replace("@[", "["), text
    return text


WITHDRAW = """module
public import Std.WP
public import Std.Tactic.Do
open Std.WP

public section
namespace Iface.P@N@

/-- Take an amount out of the balance, or fail and leave it unchanged. -/
structure Withdraw where
  withdraw : Nat → EStateM String Nat Unit
  spec : ∀ amt b : Nat,
    ⦃ fun s => s = b ⦄ withdraw amt
    ⦃ fun _ s' => amt ≤ b ∧ s' = b - amt; fun _ s' => b < amt ∧ s' = b ⦄

end Iface.P@N@
"""

# A plan: PayAll from Withdraw, the interface the same pull request introduces.
PLAN = """module
public import Spec.PayAll
public import Iface.P@N@.Withdraw
open Std.WP
set_option experimental.vcgen true

public section
namespace Contrib.P@N@
variable (W : Iface.P@N@.Withdraw)

def payAll (xs : List Nat) : EStateM String Nat Unit := do
  for x in xs do
    W.withdraw x

theorem payAll_spec (xs : List Nat) (b : Nat) (h : xs.sum ≤ b) :
    ⦃ fun s => s = b ⦄ payAll W xs ⦃ fun _ s' => s' = b - xs.sum; fun _ _ => False ⦄ := by
  vcgen [payAll, W.spec] invariants
  · fun pre _ _ s => s = b - pre.sum
  with finish

def term : Spec.PayAll := ⟨payAll W, payAll_spec W⟩
end Contrib.P@N@
"""

# A plan that goes nowhere: Withdraw from Withdraw.
IDENTITY = """module
public import Iface.P@W@.Withdraw
public section
namespace Contrib.P@N@
def term (w : Iface.P@W@.Withdraw) : Iface.P@W@.Withdraw := w
end Contrib.P@N@
"""

FILL = """module
public import Iface.P@W@.Withdraw
open Std.WP
set_option experimental.vcgen true

public section
namespace Contrib.P@N@

def withdraw (amt : Nat) : EStateM String Nat Unit := do
  let b ← get
  if amt ≤ b then set (b - amt) else throw "insufficient funds"

theorem withdraw_spec (amt b : Nat) :
    ⦃ fun s => s = b ⦄ withdraw amt
    ⦃ fun _ s' => amt ≤ b ∧ s' = b - amt; fun _ s' => b < amt ∧ s' = b ⦄ := by
  vcgen [withdraw] with finish

def term : Iface.P@W@.Withdraw := ⟨withdraw, withdraw_spec⟩
end Contrib.P@N@
"""

# A second fill of Withdraw that reuses the first one's code by importing it.
REUSE = """module
public import Contrib.P@F@
public section
namespace Contrib.P@N@
def term : Iface.P@W@.Withdraw := Contrib.P@F@.term
end Contrib.P@N@
"""

FOLD = """module
public section
namespace Lib.P@N@.Fold

def maxOf (a : Nat) (xs : List Nat) : Nat := xs.foldl max a

theorem le_maxOf (a : Nat) (xs : List Nat) : a ≤ maxOf a xs := by
  unfold maxOf
  induction xs generalizing a with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left a x) (ih _)

theorem mem_le_maxOf (a : Nat) (xs : List Nat) : ∀ y ∈ xs, y ≤ maxOf a xs := by
  unfold maxOf
  induction xs generalizing a with
  | nil => intro y h; cases h
  | cons x xs ih =>
    intro y h
    cases h with
    | head => exact Nat.le_trans (Nat.le_max_right a x) (le_maxOf _ xs)
    | tail _ h => exact ih _ y h

theorem maxOf_mem (a : Nat) (xs : List Nat) : maxOf a xs = a ∨ maxOf a xs ∈ xs := by
  unfold maxOf
  induction xs generalizing a with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rcases ih (max a x) with h | h
    · rw [List.foldl_cons, h]
      rcases Nat.le_total a x with hax | hax
      · rw [Nat.max_eq_right hax]; exact Or.inr (List.mem_cons_self ..)
      · rw [Nat.max_eq_left hax]; exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ h)

end Lib.P@N@.Fold
"""

MAX = """module
public import Spec.Max
public import Lib.P@L@.Fold

public section
namespace Contrib.P@N@
open Lib.P@L@.Fold

def term : Spec.MaxSpec :=
  ⟨fun xs _ => match xs with
      | [] => 0
      | x :: rest => maxOf x rest,
   by
    intro xs h
    match xs, h with
    | x :: rest, _ =>
      refine ⟨?_, ?_⟩
      · rcases maxOf_mem x rest with h | h
        · simp [h]
        · exact List.mem_cons_of_mem _ h
      · intro y hy
        cases hy with
        | head => exact le_maxOf x rest
        | tail _ hy => exact mem_le_maxOf x rest y hy⟩
end Contrib.P@N@
"""

# An interface nothing can meet, a plan that needs it, and its refutation.
NEG = """module
namespace Iface.P@N@
@[expose] public def Neg : Type := { n : Nat // n < 0 }
end Iface.P@N@
"""

NEG_PLAN = """module
public import Spec.Pos
public import Iface.P@N@.Neg
public section
namespace Contrib.P@N@
def term (x : Iface.P@N@.Neg) : Spec.Pos := ⟨x.val + 1, Nat.succ_pos _⟩
end Contrib.P@N@
"""

NEG_REFUTED = """module
public import Iface.P@X@.Neg
public section
namespace Contrib.P@N@
def term (x : Iface.P@X@.Neg) : False := Nat.not_lt_zero _ x.property
end Contrib.P@N@
"""

# Something `Neg` follows from, with no refutation of its own; and a plan that needs it.
DEEP = """module
namespace Iface.P@N@
@[expose] public def Deep : Type := { n : Nat // n + 1 < 1 }
end Iface.P@N@
"""

DEEP_TO_NEG = """module
public import Iface.P@X@.Neg
public import Iface.P@D@.Deep
public section
namespace Contrib.P@N@
def term (d : Iface.P@D@.Deep) : Iface.P@X@.Neg := ⟨d.val, by have := d.property; omega⟩
end Contrib.P@N@
"""

DEEP_PLAN = """module
public import Spec.Pos
public import Iface.P@D@.Deep
public section
namespace Contrib.P@N@
def term (d : Iface.P@D@.Deep) : Spec.Pos := ⟨d.val + 1, Nat.succ_pos _⟩
end Contrib.P@N@
"""

GOOD_TERM = "def term : Spec.Pos := ⟨1, by decide⟩"


def pos(n: int, body: str = GOOD_TERM, head: str = "", outside: str = "") -> str:
    """A contribution providing `Spec.Pos`, with `body` inside its namespace."""
    return (f"module\npublic import Spec.Pos\n{head}\npublic section\n{outside}\n"
            f"namespace Contrib.P{n}\n{body}\nend Contrib.P{n}\n")


def benign(n: int) -> str:
    return (HERE / "corpus" / "Benign.lean").read_text().replace("PN", f"P{n}")
