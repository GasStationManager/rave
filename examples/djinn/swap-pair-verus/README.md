# swap-pair-verus

A user-defined struct argument. `swap_pair` takes `&mut Pair` and the spec
compares the fields with `old`. The fill is a root fill: the gate re-runs
Djinn verify on this crate.

See [DJINN.md](../../../DJINN.md).
