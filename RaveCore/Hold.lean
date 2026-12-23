/-!
# Holding a merge

The gate decides that a contribution is a true judgment. A project may ask
for more before main moves: that a check of its own succeeded for the commit
being merged, and that no label holds the pull request. This file decides,
from what the shell read, whether an accepted contribution is merged now.

A hold is not a refusal. The contribution is accepted; it waits.
-/

namespace Rave

/-- What a project asks for before a merge, from `[merge]` in `rave.toml` on
main. Empty lists ask for nothing. -/
structure MergeRule where
  requireChecks : List String := []
  holdLabels : List String := []
  deriving Repr, BEq, Inhabited

/-- One run of a check, for the commit being merged, as the service reports
it. `status` is `completed` when it is over; `conclusion` then says how. -/
structure CheckRun where
  name : String
  status : String
  conclusion : String
  deriving Repr, BEq, Inhabited

/-- Why an accepted contribution is not merged now. -/
inductive HoldReason where
  /-- a required check has no run for this commit -/
  | checkMissing (name : String)
  /-- its newest run is not over -/
  | checkRunning (name : String)
  /-- its newest run is over, and did not succeed -/
  | checkFailed (name conclusion : String)
  /-- the pull request carries a label that holds it -/
  | label (name : String)
  deriving Repr, BEq, Inhabited

/-- The newest run of the check `name`: the last in the list, which the
shell gives oldest first. A check run again is judged by its newest run. -/
def newestRun (runs : List CheckRun) (name : String) : Option CheckRun :=
  (runs.filter (·.name == name)).getLast?

/-- What one required check says. -/
def checkHold (runs : List CheckRun) (name : String) : Option HoldReason :=
  match newestRun runs name with
  | none => some (.checkMissing name)
  | some r =>
    if r.status != "completed" then some (.checkRunning name)
    else if r.conclusion != "success" then some (.checkFailed name r.conclusion)
    else none

/-- Every reason to hold: the required checks in the rule's order, then the
labels in the rule's order. -/
def holdReasons (rule : MergeRule) (runs : List CheckRun) (labels : List String) : List HoldReason :=
  rule.requireChecks.filterMap (checkHold runs)
    ++ (rule.holdLabels.filter labels.contains).map .label

/-- Whether an accepted contribution is merged now. A maintainer may go on
past the holds (`past`); nothing else does. -/
def mergeNow (rule : MergeRule) (runs : List CheckRun) (labels : List String) (past : Bool) : Bool :=
  past || (holdReasons rule runs labels).isEmpty

end Rave
