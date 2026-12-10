import RaveCli.Wire

/-- `rave-core`: one JSON request on stdin, one JSON reply on stdout.
Exit status 2 when the request cannot be read. -/
def main : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  match Lean.Json.parse input >>= Rave.Wire.handle with
  | .ok reply => IO.println reply.compress; return 0
  | .error e => IO.eprintln s!"rave-core: {e}"; return 2
