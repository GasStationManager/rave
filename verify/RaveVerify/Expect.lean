module

public import Veil
public meta import Lean.Elab.Command

/-! A check that is meant to fail. `#expect_violation p in cmd` runs a model
checking command and succeeds exactly when it reports a violation of the
property `p`. It is how the faults that the protocol once had, and the
assumptions it cannot do without, are kept as tests of the model. -/

open Lean Elab Command

namespace RaveVerify

elab "#expect_violation " n:ident " in " c:command : command => do
  let before := (← get).messages
  let tasks := (← get).snapshotTasks
  modify ({ · with messages := {}, snapshotTasks := #[] })
  let thrown ← try elabCommand c; pure none catch e => pure (some (← e.toMessageData.toString))
  -- A checker reports from a task of its own: wait for it, as `#guard_msgs` does.
  let got := (← get).snapshotTasks.foldl (· ++ ·.get.getAll.foldl (· ++ ·.diagnostics.msgLog) MessageLog.empty)
    (← get).messages
  modify ({ · with messages := before, snapshotTasks := tasks })
  let texts := (← got.toList.mapM (·.toString)) ++ thrown.toList
  let want := s!"(violates: {n.getId})"
  unless texts.any (fun t => (t.splitOn want).length > 1) do
    throwError "expected a violation of {n.getId}; the check said:\n{"\n".intercalate (texts.map (fun t => (t.take 400).toString))}"
  logInfo m!"as expected: a violation of {n.getId}"

end RaveVerify
