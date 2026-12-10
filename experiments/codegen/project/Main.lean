module
public import Lib.Evil
public def main : IO Unit := do
  (report ++ evilReport).forM IO.println
  IO.println ((report.map String.length).foldr (· + ·) 0)
