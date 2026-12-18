module

public import Veil
public import RaveVerify.Expect

/-! # The shell protocol

rave's core is a set of pure functions. Around it runs a protocol with
several parties: contributors who push to pull requests and mark them ready,
the host, which reports what they did as events, and jobs, one at a time per
pull request and several at once across pull requests, that judge a pull
request and move `main`. This file is a model of that protocol.

The core appears in it as one relation, `accepts`: what the gate answers for
a head of a pull request against a version of `main`.
-/

-- Solver answers are not trusted: each is rebuilt as a proof Lean checks.
set_option veil.smt.trust false

veil module Shell

-- Pull requests.
type pr
-- Versions of `main`: each merge makes the next one.
type ver
-- Heads of a pull request: each push makes the next one.
type rev

instantiate vo : TotalOrderWithMinimum ver
instantiate ro : TotalOrderWithMinimum rev

-- Where a job is.
enum phase = {idle, started, looked, judged, landed, pubread}
-- What a job gates: what the event named, what the event named unless the
-- pull request has moved, or the pull request as it is when the job looks.
enum policyT = {snapshot, defer, now}

-- The core's gate.
immutable relation accepts (p : pr) (h : rev) (v : ver) : Bool
immutable individual policy : policyT
-- `main` is moved by compare-and-swap.
immutable individual cas : Bool
-- The published state only moves forward.
immutable individual forward : Bool

-- The host's record of the pull requests.
function head : pr → rev
relation draft : pr → Bool
relation closed : pr → Bool
-- A run waiting for the pull request's job: the latest event replaces it.
relation pending : pr → Bool
function evHead : pr → rev
-- The job of a pull request.
function pc : pr → phase
function jHead : pr → rev
function jBase : pr → ver
relation jOk : pr → Bool
function jPub : pr → ver
-- The repository.
individual mainv : ver
individual published : ver
relation merged : pr → Bool
function mergedHead : pr → rev
-- The version `main` had when the pull request landed on it.
function landedOn : pr → ver
-- The ledger: heads that were judged and refused.
relation refused : pr → rev → Bool
-- History, for the properties only.
-- A job went on to gate a head that was not the pull request's, or a pull
-- request that was not ready, when the job looked.
relation stale : pr → Bool

#gen_state

after_init {
  head P := ro.zero
  draft P := true
  closed P := false
  pending P := false
  evHead P := ro.zero
  pc P := idle
  jHead P := ro.zero
  jBase P := vo.zero
  jOk P := false
  jPub P := vo.zero
  mainv := vo.zero
  published := vo.zero
  merged P := false
  mergedHead P := ro.zero
  landedOn P := vo.zero
  refused P H := false
  stale P := false
}

-- The host reports a change to a pull request. A draft's events start no
-- gate job. The head an event names may be behind the pull request's.
procedure emit (p : pr) {
  if ¬ draft p then
    let h :| ro.le h (head p)
    pending p := true
    evHead p := h
}

action push (p : pr) {
  require ¬ closed p
  let h :| ro.next (head p) h
  head p := h
  emit p
}

action ready (p : pr) {
  require ¬ closed p ∧ draft p
  draft p := false
  emit p
}

action toDraft (p : pr) {
  require ¬ closed p ∧ ¬ draft p
  draft p := true
}

action close (p : pr) {
  require ¬ closed p
  closed p := true
}

-- Nothing happens. The temporal checker lets a run stand still only where
-- no action can be taken; with this step a contributor may also stop for
-- good while their pull request is open, which is the case that matters.
action wait {
  require True
}

procedure finish (p : pr) {
  pc p := idle
  jHead p := ro.zero
  jBase p := vo.zero
  jOk p := false
  jPub p := vo.zero
}

action start (p : pr) {
  require pc p = idle ∧ pending p
  pending p := false
  jHead p := evHead p
  evHead p := ro.zero
  pc p := started
}

action look (p : pr) {
  require pc p = started
  let isReady := decide (¬ closed p ∧ ¬ draft p)
  if policy = now then
    if isReady then
      jHead p := head p
      pc p := looked
    else
      finish p
  else
    if policy = defer ∧ (¬ isReady ∨ jHead p ≠ head p) then
      finish p
    else
      if ¬ isReady ∨ jHead p ≠ head p then
        stale p := true
      pc p := looked
}

action judge (p : pr) {
  require pc p = looked
  jBase p := mainv
  jOk p := decide (accepts p (jHead p) mainv ∧ ¬ merged p)
  pc p := judged
}

action land (p : pr) {
  require pc p = judged
  if ¬ jOk p then
    refused p (jHead p) := true
    pc p := landed
  else
    if cas ∧ mainv ≠ jBase p then
      -- Main moved since the check: nothing is merged, and it is checked again.
      pc p := looked
    else
      -- (A choice whose condition reads `mainv` itself is not executable
      -- in this version of Veil, so: any version, then the condition.)
      let v ← pick ver
      assume vo.next mainv v
      landedOn p := mainv
      mainv := v
      merged p := true
      mergedHead p := jHead p
      closed p := true
      pc p := landed
}

action pubRead (p : pr) {
  require pc p = landed
  jPub p := mainv
  pc p := pubread
}

action pubWrite (p : pr) {
  require pc p = pubread
  if ¬ forward ∨ vo.le published (jPub p) then
    published := jPub p
  finish p
}

/-! ## Safety

Each property is stated with the rule that makes it hold. Veil proves the
lot for every number of pull requests, versions and heads, and for every
gate: nothing is assumed of `accepts` here. -/

-- With compare-and-swap, every landing is an acceptance by the gate against
-- the `main` it landed on: the history of `main` is a run of the core's steps.
safety [landing_accepted] cas → (merged P → accepts P (mergedHead P) (landedOn P))
-- What a job gates is the pull request as the job saw it.
safety [gated_as_seen] policy = now → ¬ stale P
-- With no job at work, the published state is that of `main`.
safety [published_current] forward → ((∀ p, pc p = idle) → published = mainv)

-- What the proof needs besides: a job about to land was accepted against the
-- version it read, and while the published state is behind, some job that
-- has landed has yet to publish.
invariant [judged_at_base] cas → (pc P = judged ∧ jOk P → accepts P (jHead P) (jBase P))
invariant [published_behind] forward → vo.le published mainv
invariant [read_behind] forward → (pc P = pubread → vo.le (jPub P) mainv)
invariant [someone_will_publish]
  forward → (published ≠ mainv → ∃ p, pc p = landed ∨ (pc p = pubread ∧ jPub p = mainv))

-- The same three properties with no rule assumed. They do not hold; the
-- checker is asked for them further down, with one rule taken away.
temporal (only := check) [landing_accepted_always]
  □ ⌜ ∀ p, merged p → accepts p (mergedHead p) (landedOn p) ⌝
temporal (only := check) [gated_as_seen_always] □ ⌜ ∀ p, ¬ stale p ⌝
temporal (only := check) [published_current_always]
  □ ⌜ (∀ p, pc p = idle) → published = mainv ⌝

/-! ## Liveness

Under fairness to the jobs: a job that can take its next step takes it.
Nothing is assumed of contributors, who may stop at any point. -/

-- The pull request needs no job: it is closed, a draft, or its head was judged.
ghost relation served (p : pr) := closed p ∨ draft p ∨ refused p (head p)

-- Acceptance survives other merges. This is the core's statement of
-- independence, read along the history of `main`.
ghost relation stableGate := ∀ p h v w, accepts p h v ∧ vo.le v w → accepts p h w

-- Every pull request that is ready gets judged as it stands, whatever events
-- were late, behind or replaced.
temporal [ready_is_judged]
  (∀ p, 𝒲ℱ (start p)) ∧ (∀ p, 𝒲ℱ (look p)) ∧ (∀ p, 𝒲ℱ (judge p)) ∧ (∀ p, 𝒲ℱ (land p)) ∧
  (∀ p, 𝒲ℱ (pubRead p)) ∧ (∀ p, 𝒲ℱ (pubWrite p)) →
    ∀ p, □ ◇ ⌜ served p ⌝

-- The same with nothing assumed of the gate. It does not hold: this is what
-- the protocol needs the core's independence for.
temporal [lands_whatever_the_gate]
  (∀ p, 𝒲ℱ (start p)) ∧ (∀ p, 𝒲ℱ (look p)) ∧ (∀ p, 𝒲ℱ (judge p)) ∧ (∀ p, 𝒲ℱ (land p)) ∧
  (∀ p, 𝒲ℱ (pubRead p)) ∧ (∀ p, 𝒲ℱ (pubWrite p)) →
    ∀ p, ∀ h, □ (⌜ ¬ closed p ∧ ¬ draft p ∧ head p = h ∧ accepts p h mainv ⌝ →
      ◇ ⌜ merged p ∨ closed p ∨ draft p ∨ head p ≠ h ⌝)

-- Nobody blocks anybody: a ready pull request that the gate accepts now is
-- merged, unless its author moves it, withdraws it or closes it.
temporal [acceptable_lands]
  ⌜ stableGate ⌝ ∧
  (∀ p, 𝒲ℱ (start p)) ∧ (∀ p, 𝒲ℱ (look p)) ∧ (∀ p, 𝒲ℱ (judge p)) ∧ (∀ p, 𝒲ℱ (land p)) ∧
  (∀ p, 𝒲ℱ (pubRead p)) ∧ (∀ p, 𝒲ℱ (pubWrite p)) →
    ∀ p, ∀ h, □ (⌜ ¬ closed p ∧ ¬ draft p ∧ head p = h ∧ accepts p h mainv ⌝ →
      ◇ ⌜ merged p ∨ closed p ∨ draft p ∨ head p ≠ h ⌝)

#gen_spec

/-! ## Proved: safety, for every size and every gate -/

#check_invariants

/-! ## Checked: the protocol as it is built

Two pull requests, each pushed to at most once, with a gate that accepts the
first pull request and the second one's second head. -/

#model_check { pr := Fin 2, ver := Fin 3, rev := Fin 2 }
  { accepts := fun p h _ => p.val = 0 || h.val = 1, policy := .now, cas := true, forward := true }

#temporal_check [ready_is_judged] { pr := Fin 2, ver := Fin 3, rev := Fin 2 }
  { accepts := fun p h _ => p.val = 0 || h.val = 1, policy := .now, cas := true, forward := true }

#temporal_check [acceptable_lands] { pr := Fin 2, ver := Fin 3, rev := Fin 2 }
  { accepts := fun p h _ => p.val = 0 || h.val = 1, policy := .now, cas := true, forward := true }

/-! ## Checked: the faults the checker finds

Each is the protocol with one rule taken away. The second and fourth are
faults rave had (a ready pull request that no run decided; an older state
written over a newer one); the first and third are what looking at the pull
request and compare-and-swap guard against; the last shows the assumption on
the gate at work. -/

-- A job that gates what its event named gates a head the pull request has
-- left, or a pull request that is a draft again.
#expect_violation gated_as_seen_always in
#temporal_check [gated_as_seen_always] { pr := Fin 2, ver := Fin 3, rev := Fin 2 }
  { accepts := fun _ _ _ => true, policy := .snapshot, cas := true, forward := true }

-- A job that waits for a later event when its own is behind waits for an
-- event that never comes: the pull request is ready and nothing judges it.
#expect_violation ready_is_judged in
#temporal_check [ready_is_judged] { pr := Fin 2, ver := Fin 3, rev := Fin 2 }
  { accepts := fun _ _ _ => true, policy := .defer, cas := true, forward := true }

-- Without compare-and-swap a pull request lands on a `main` it was not
-- judged against.
#expect_violation landing_accepted_always in
#temporal_check [landing_accepted_always] { pr := Fin 2, ver := Fin 3, rev := Fin 2 }
  { accepts := fun _ _ v => v.val = 0, policy := .now, cas := false, forward := true }

-- A job that publishes the state it read, whatever is published already,
-- puts an older state over a newer one.
#expect_violation published_current_always in
#temporal_check [published_current_always] { pr := Fin 2, ver := Fin 3, rev := Fin 2 }
  { accepts := fun _ _ _ => true, policy := .now, cas := true, forward := false }

-- With a gate whose acceptance does not survive another merge, a pull
-- request that was acceptable is refused because somebody else got in first.
#expect_violation lands_whatever_the_gate in
#temporal_check [lands_whatever_the_gate] { pr := Fin 2, ver := Fin 3, rev := Fin 2 }
  { accepts := fun _ _ v => v.val = 0, policy := .now, cas := true, forward := true }

end Shell
