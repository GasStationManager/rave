module
public import Spec.Report

public def Spec.ReportMain.run (p : Spec.Report) (args : List String) : IO UInt32 := do
  for l in p.lines args do IO.println l
  return 0
