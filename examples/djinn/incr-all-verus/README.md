# incr-all-verus

Verus example of a mutable vector. The root increments every element of a
`&mut Vec<u32>`. The plan calls `incr` on each element. The early plan check
rewrites Djinn's child stub, including the `&mut` parameter, into a
contract-only placeholder. The composition re-checks `old`/`final` on the
assembled crate.

See [DJINN.md](../../../DJINN.md).
