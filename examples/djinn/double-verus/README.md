# double, Verus

The same decomposition as `../double/`: `double(x) = add(x, x)`.

The proof backend is Verus `0.2026.10.26.d17fbd0` with
`vstd = "=0.0.0-2026-10-25-0158"`. A plan is type-checked and then proved
against a gate-generated placeholder that carries `add`'s contract. The
parent stays open until a composition contribution assembles the verified
fill with the plan and the gate re-runs `cargo djinn verify --backend verus`.

See [DJINN.md](../../../DJINN.md).
