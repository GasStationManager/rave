# distinct-sum

A Djinn project for Rave: sum the distinct elements of a `u32` slice.

The root is `Spec.distinct_sum`. A plan reduces it to `dedup` then `sum`.
On this backend the plan may merge after `cargo check` against stubs of
those children. The parent is not solved until a composition contribution
re-runs verification on the assembled crate.

`fills/dedup` and `fills/sum` are the Lean fills. `composition/` holds the
proof of the assembled crate: the dedup result is the unique first-occurrence
list, and the sum of that list is the root result. The original specification
does not lower on the Verus backend; see [DJINN.md](../../../DJINN.md).

This directory is the project's trusted specification. Contributions live
under `Iface/` and `Contrib/` as pull requests, as in the Lean layout,
with `.rs` files and a `claim.toml`.
