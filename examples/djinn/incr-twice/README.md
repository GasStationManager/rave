# incr-twice

Lean/Aeneas example of a mutable reference. The root `incr_twice` takes
`&mut u32` and requires the final value to be `old(*c) + 2`. The plan calls
`incr` twice. Aeneas lowers `&mut u32` to a backward function that returns
the final value, so the composition proof threads that returned value from
the first call into the second.

See [DJINN.md](../../../DJINN.md).
