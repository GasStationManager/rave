import RaveCore.Statements

/-!
# From the core's statements to the protocol's assumption

The model of the shell protocol (`RaveVerify.Shell`) knows the core as one
relation, `accepts p h v`: the gate's answer for head `h` of pull request `p`
against version `v` of `main`. Its liveness property, that nobody blocks
anybody, assumes of that relation that it is stable: an acceptance survives
the merges of others.

This file says where that assumption comes from. The model's safety property
`landing_accepted` gives a `History`: every version of `main` is made from
the one before by a pull request the gate accepted against it. The core's
statement of independence speaks of two pull requests accepted against one
base. Along a history the two meet: a pull request accepted against a version
is accepted against every later one.

`Rave.Statements.independence_stmt` is a hypothesis here. It is one of the
core's statements, checked on generated inputs and not proved yet; when it is
proved, `stable_along_history` holds outright.

What stays outside is said in `GateInput` itself: the gate is told what was
observed about a pull request (that it builds, what its compiled modules
contain). That those observations are the same against a later `main` is a
fact about Lean's builds, not about the core.
-/

namespace RaveVerify

open Rave Rave.Statements

/-- A history of `main` as the shell protocol makes it: `files v` is every
path on `main` at version `v`, and `landed v` is what the gate was asked
about the pull request whose merge made version `v + 1`. -/
structure History where
  files : Nat → List String
  landed : Nat → GateInput
  /-- The pull request that landed on version `v` was judged against it. -/
  judged : ∀ v, (landed v).baseFiles = files v
  /-- And accepted: the model's `landing_accepted`. -/
  accepted : ∀ v, ∃ a, gate (landed v) = .accept a
  /-- The next version holds what it added. -/
  step : ∀ v, files (v + 1) = files v ++ (landed v).changes.map (·.path)

/-- The gate's answer for a pull request against version `v` of a history:
what the model calls `accepts`. `b` carries the pull request's head and what
was observed about it. -/
def History.acceptsAt (H : History) (b : GateInput) (v : Nat) (r : Accepted) : Prop :=
  gate { b with baseFiles := H.files v } = .accept r

/-- The protocol's assumption on the gate, from the core's independence: a
pull request accepted against a version of `main` is accepted, with the same
result, against every later version. The pull request is not one of those
that landed in between, and the project's roots and configuration did not
change. -/
theorem stable_along_history (ind : independence_stmt) (H : History) (b : GateInput)
    (other : ∀ v, (H.landed v).pr ≠ b.pr)
    (roots : ∀ v, (H.landed v).roots = b.roots)
    (config : ∀ v, (H.landed v).config = b.config)
    (v : Nat) (r : Accepted) (hv : H.acceptsAt b v r) :
    ∀ w, v ≤ w → H.acceptsAt b w r := by
  intro w hw
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hw
  clear hw
  induction k with
  | zero => exact hv
  | succ k ih =>
    obtain ⟨a, ha⟩ := H.accepted (v + k)
    have h := ind (H.landed (v + k)) { b with baseFiles := H.files (v + k) } a r
      (other _) (H.judged _) (roots _) (config _) ha ih
    show gate { b with baseFiles := H.files (v + k + 1) } = .accept r
    rw [H.step (v + k)]
    exact h

end RaveVerify
