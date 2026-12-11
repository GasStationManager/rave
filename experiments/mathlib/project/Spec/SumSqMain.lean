module
public import Spec.SumSq

public def Spec.SumSqMain.run (p : Spec.SumSq) (args : List String) : IO UInt32 := do
  for a in args do IO.println s!"{a}: {p.f a.toNat!}"
  return 0
