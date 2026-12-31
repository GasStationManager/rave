# double

A Djinn project for Rave: `double(x) = x + x`, when that fits in a `u32`.

The root is `Spec.double`. A plan reduces it to one child, `add`. On this
backend the plan may merge after `cargo check` against a stub of `add`.
The parent stays open until a composition contribution assembles the plan
with a fill of `add` and the gate re-runs `cargo djinn verify`.

`fills/add/` is a verified fill of `add`. `composition/` holds the proofs
of the assembled crate. The gate ignores any `report.toml` and re-runs
verification. See [DJINN.md](../../../DJINN.md).

The distinct-sum plan in `../distinct-sum/` is the larger decomposition
from the owner's experiment. Its child proofs are not in this change.
