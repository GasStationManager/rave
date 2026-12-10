module
public import Spec.PayAll

/-- Pay the amounts given on the command line out of a balance of 10. -/
public def Spec.PayAllMain.run (p : Spec.PayAll) (args : List String) : IO UInt32 := do
  match (p.payAll (args.map String.toNat!)).run 10 with
  | .ok _ s => IO.println s!"ok {s}"; return 0
  | .error e s => IO.println s!"err {e} {s}"; return 1
