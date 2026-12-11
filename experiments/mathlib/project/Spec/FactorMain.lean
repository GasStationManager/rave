module
public import Spec.Factor

public def Spec.FactorMain.run (p : Spec.Factor) (args : List String) : IO UInt32 := do
  for a in args do IO.println s!"{a} = {p.factors a.toNat!}"
  return 0
