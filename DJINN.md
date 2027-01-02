# Djinn as a specification language

This note is the Djinn backend of Rave. The Lean path in [DESIGN.md](DESIGN.md)
is unchanged: default import roots, default extensions, and the parametric
barrier still apply to every project whose `backend` is `lean`.

## What a project holds

`rave.toml` names `backend = "djinn"` and `proof_backend = "lean"` or
`"verus"`.

| role | Lean path | Djinn path |
|---|---|---|
| interface | a closed Lean type | a Djinn declaration: Rust signature plus Djinn spec, in `Spec/<Name>.rs` or `Iface/P<n>/<Name>.rs` |
| fill | a closed term of that type | a Djinn crate: Rust implementation and proofs |
| plan | a parametric term, checked before children exist | Rust that calls the children |
| composition | the plan *is* the composition proof | a later contribution that re-verifies the assembled crate |

Interfaces are immutable once merged. A different specification is a
different interface. The gate lowers nothing by trusting a contributor:
for a fill or a composition it deletes any shipped `djinn/report.toml` (and
`djinn/verus/report.toml`) and re-runs `cargo djinn verify` (or
`cargo djinn verify --backend verus`).

## Encoding

A Djinn `fn` is the interface. Callers may rely on its `requires` and on
the relation in its body. Unambiguity is Djinn's obligation: one output
per input. That is stricter than a Lean `DedupSpec` that allows any order;
the example therefore specifies first-occurrence order.

The trusted generator is Djinn's. On the Lean proof backend it emits the
precondition and the relation in Lean, Charon and Aeneas translate the
Rust, and Lean's kernel checks the obligations. On the Verus backend it
emits `spec fn`s and Verus checks the contracts.

Rave's interface id is the file: `Spec.distinct_sum` for
`Spec/distinct_sum.rs`, `Iface.P3.dedup` for `Iface/P3/dedup.rs`. The
function name is the last component.

## Deferred composition, and what that costs

On the Lean path a plan is a function of its children's interfaces. The
gate checks it with no child in existence, and a fill can replace another
without touching the plan (DESIGN.md §4.2).

Djinn's generator and Aeneas translate a crate whose callees are concrete
functions. A parametric Lean plan over Aeneas models can be written by
hand (the distinct-sum experiment did), but this backend does not yet
emit that lift automatically.

On the Lean proof backend a plan is accepted after cheap early checks:

1. the claim names interfaces that exist;
2. the gate writes stub children with those signatures and body
   `unimplemented!()`;
3. `cargo check` must succeed, so types, ownership and borrows are
   checked before any child exists;
4. optionally, Charon/Aeneas may be run to see that the plan is in the
   translatable subset. That step is not required for acceptance.

The accepted plan has `composition = pending`. Status lists it under
`composition_pending` once every child is solved. The parent stays open.
A later **composition** contribution names the plan and one solution per
child, and ships the proofs of the assembled crate. A child solution may
be a fill or a composition of that child. The gate writes the crate from
the parent specification, those solutions and the plan, then re-runs
verification. The gate writes `src/spec.rs` from the interface. Only that
proved contribution can solve the parent.

`examples/djinn/quadruple/` is two levels: `quadruple` calls `double`,
and `double` calls `add`. The parent composition names the `double`
composition.

A fill's solution is one file: `djinn/solution/mod.rs`, or
`djinn/verus/solution/mod.rs` on Verus. The gate concatenates those
files. Two children that each embed the same grandchild therefore define
that function twice, and the assembled crate does not verify. Each child
solution must name only the functions that child adds.

The composition's manifest records the plan and the child solutions it
was verified with as `imports`. Excising one of those removes the
composition. The link binds each child to the solution that composition
named, not to the lowest-numbered solution of that interface.

On the Lean proof backend a plan merges after a type-check. Judging that
plan needs the Djinn toolchain installed: a missing tool is `gate_error`,
not a pass. A later contribution with `kind = "retire"` and
`retires = <plan>` withdraws that plan only when the same account sent
the plan, and only while the plan is still pending. The retired plan no
longer keeps its children on the work list, and it still does not solve
its parent. Anyone else cannot retire it. A maintainer can still remove a
plan by excision. Refutations stay refused. The Verus plan check refuses
a plan that does not meet the parent contract.

Trust implication: the composition proof is about *this* combination of
fills, not about every fill of the children's interfaces. Replacing a
fill requires a new composition proof. A pending plan cannot make a false
parent look solved: `ready` ignores a contribution whose composition is
pending. The weaker point is modularity, not soundness of a merged
composition: two fills of one child are not interchangeable until each
assembled crate has been verified.

This is the limitation the owner accepted for the first Djinn backend.
The Lean path is not relaxed to match it.

## Early checks and the gate

The core decision is `RaveCore/Djinn.lean`. The shell (`rave/djinn.py`)
observes. A Lean project's gate still refuses `Contrib/P<n>/claim.toml`
and every other non-Lean path.

Fill and composition: verification is re-run. A `report.toml` that says
`pass = true` is ignored.

The gate writes the crate manifest. It sets the `djinn` path, `spec =
"src/spec.rs"`, and, on Verus, the pinned `vstd` and the gate's Verus
binary. The only key it copies from the contribution is `namespace`, and
only when that value is a plain identifier. A vendored `djinn`, another
`spec` file, a `vstd` path, or a contributor `verus`, `charon`, or
`aeneas` path is not used. `build.rs`, `.cargo/`, and any dependency other than `djinn` and `vstd`
are refused. A fill is assembled in a fresh directory: the gate writes
`Cargo.toml`, `src/spec.rs` and `src/lib.rs`, and copies only the
solution and the proofs. A `rust-toolchain.toml`, `Cargo.lock` or
`Charon.toml` in the contribution is not built. A new `Iface/` file is
lowered with `cargo djinn translate` before it is accepted. A refused
fill or composition returns the verifier log.

`cargo check` and `cargo djinn verify` run under bubblewrap: no network,
the crate writable, the tool directories and the Mathlib and Djinn Lake
caches read-only. The sandbox reads a Cargo home's `registry`, `git` and
`bin`, not the Cargo home itself, and it does not read the home directory
or the whole of `~/.cache`. The gate does not edit `~/.gitconfig`. It
gives the child a temporary home whose git config has no remote rewrites.

If `cargo-djinn`, Verus, or bubblewrap is missing, or a check times out,
the bot records `gate_error` and does not record a refusal. The same
commit is judged again once the gate can run.

`partial_fixpoint` (Aeneas's encoding of some recursive functions) is
allowed on this backend when Djinn's `impl_correct` obligation is proved:
that obligation requires an `ok` result, which implies termination.

## Aeneas and Rave's Lean gate

A Djinn project does not send Aeneas modules through Rave's Lean probe.
If a Lean project wants to hold lowered Aeneas files, it may set
`gate.profile = "aeneas"`. That profile is opt-in. It adds import roots
(Aeneas, Mathlib, and their Lake dependencies), the axiom
`Djinn.Vocab.platform_64`, and extensions measured on Djinn output:

- `Lean.Elab.PartialFixpoint.eqnInfoExt` and `Lean.Meta.congrKindsExt`
  (from the earlier local experiment on Lean 4.38);
- `rust_loop` and `rust_loop_body` (measured here on Djinn's translation
  of `count_negative`, Lean 4.35, Aeneas 16f463e6);
- the module-docstring extension.

Default Lean projects do not get these. The profile does **not** relax
the namespace rule. Auto-generated helpers that land outside the
contribution namespace are still refused; an adapter that wants the Lean
gate must rename them into the contribution's namespace. The default
allowlist is not widened.

Measured here: compiling ClampDemo.Code.Funs and ClampDemo.Proofs produced
no declarations outside the `ClampDemo` namespace. The earlier experiment's
helpers `Aeneas.Std.alloc.vec.Vec.deref.eq_1` and
`Aeneas.Std.U64.ofNat.congr_simp` were not re-observed on this clamp
build; they remain a documented risk for modules that use those Aeneas
definitions.

## Verus

With `proof_backend = "verus"`, fills and compositions are checked with
`cargo djinn verify --backend verus`. That command regenerates Djinn's
trusted files, audits the implementer's sources, and runs the pinned
Verus with `--no-cheating`. The gate writes `vstd =
"=0.0.0-2026-10-25-0158"` and its own Verus binary into the manifest. A
path the contribution shipped is not used.

Verus is modular: a caller uses only `requires`/`ensures`. Djinn's own
verify emits a contract stub only for a function that already has an
implementation, and `--no-cheating` refuses `external_body`. The gate
therefore does the early plan check itself:

1. audit the plan for the same escape tokens Djinn bans (`assume`,
   `admit`, `external_body`, `assume_specification`, and the rest of
   Djinn's Verus audit list);
2. `cargo check` the plan against unimplemented child signatures;
3. ask Djinn to translate the parent interface together with the child
   interfaces, so the contracts are Djinn's lowering;
4. keep each child stub's signature and contract, and replace only the
   body with a gate-written `external_body` placeholder;
5. run the pinned Verus on the plan against those placeholders.

The contributor never supplies the placeholders. The plan calls children
as `crate::spec::<child>(...)`, which is how a Djinn Verus solution calls
another specification function. A plan that type-checks but does not
establish the parent's contract is refused.

The leftover check after rewriting a child looks for `crate::solution::<child>(`.
A bare substring match is wrong when one child name is a prefix of another:
`incr` is a prefix of `incr_all`, and the parent stub still calls
`crate::solution::incr_all`.

## Mutable references, slices, and user types

Djinn accepts `&mut` parameters. A specification talks about the entry
value with `old(...)` and, on Verus, about the final value with
`final(...)`.

On the Lean proof backend, Aeneas lowers `&mut T` to a backward function
that takes the entry value and returns the final value. The example
`examples/djinn/incr-twice` fills `incr(c: &mut u32)` and composes
`incr_twice` by calling that child twice. The composition proof uses the
value returned by the first call as the argument of the second. A fill
that leaves the counter unchanged is refused. A plan that increments only
once still type-checks, because the Lean early check does not see the
child contract; the composition of that plan is refused when Djinn
re-verifies the assembled crate.

On the Verus proof backend, the example `examples/djinn/incr-all-verus`
increments every element of a `&mut Vec<u32>` by calling `incr` on each
element. The early plan check keeps Djinn's lowered `&mut` contract on
the placeholder. A plan that leaves an element unchanged, and a plan that
increments an element twice, are refused. The composition re-checks
`old`/`final` on the assembled crate. The uniqueness obligation for the
vector result needs `assert(o1 =~= o2)` in the composition proofs.

Slices and `Vec` inputs work on the Lean backend. `examples/djinn/distinct-sum`
now has verified fills of `dedup` and `sum` and a composition proof that
solves `Spec.distinct_sum`. The dedup result is the unique first-occurrence
list. A fill that returns an empty vector is refused.

The same distinct-sum specification does not lower on Verus. Djinn's
Verus translator rejects `nodup(&t);` because `nodup` is a predicate used
as a statement (`nodup` must have exactly one output to be used as a
value). That is a Djinn Verus limitation, not a gate refusal. The Lean
backend accepts the original specification.

User-defined structs and enums with named fields and no generics are
accepted by Djinn on both backends. `swap_pair(&mut Pair)` and
`flip(&mut Flag)` verify as root fills on Lean and on Verus. The specs
compare fields, or match on the enum, so Verus does not need a
`Structural` impl. A Lean fill that leaves the pair unchanged is refused.
Generic structs, tuple structs, and enums with payloads were not tried.

This early check runs Verus without `--no-cheating`, because the
placeholders are `external_body`. That is sound only together with the
audit: contributor files that contain `external_body` or any other escape
are refused before Verus runs. The placeholders are not part of the
merged artifact.

The trait encoding in DESIGN.md §10 also verified on the `double`/`add`
example, with `--no-cheating` left on: a trait method carried `add`'s
contract and a generic `double` used only that contract. The gate does
not use that encoding, because the assembled solution has to call the
concrete child, and rewriting a contributor plan into trait calls would
be a second trusted translator.

The combining proof is still deferred. A modular plan check shows that
*this* plan meets the parent contract if each child meets its contract.
It does not solve the parent. After the children are filled, a
composition contribution re-runs Djinn's Verus verify on the assembled
crate, with `--no-cheating`. The assembled specification is the parent
interface plus the child interfaces, so each child is checked again
against its own declaration. Replacing a fill still needs a new
composition proof.

A Verus `PASS` trusts Verus, Z3, `vstd`, Djinn's lowering, and, for the
early plan check, the gate's placeholder stubs. It does not go through
Lean's kernel.

## Version pinning

| tool | version used or required |
|---|---|
| Rave's own Lean | v4.36.0 (`lean-toolchain` of this repository) |
| Djinn examples / this prebuilt bundle | Lean v4.35.0, Aeneas 16f463e6, Charon nightly-2026-09-17 |
| Owner's earlier Aeneas experiment | official Aeneas nightly-2026.12.29-f06cd91, Lean v4.38.0-rc2 |
| Verus | official release `0.2026.10.26.d17fbd0`, x86-linux zip sha256 `361674d05f0c1b2c9c3f4d5bc56a8fb2ab9241ed0cceca27780668c292bb4940` |
| `vstd` | `=0.0.0-2026-10-25-0158`, the pin rust-djinn records for that Verus release |
| Rust for that Verus | `1.99.1-x86_64-unknown-linux-gnu` |

Install Verus from
<https://github.com/verus-lang/verus/releases/tag/release/0.2026.10.26.d17fbd0>,
check the zip hash, unpack it, and set `RAVE_VERUS` or `DJINN_VERUS` to
the `verus` binary. The first run needs the Rust toolchain above; leave
it installed. The gate refuses any other Verus version string.

The `djinn` crate comes from `RAVE_DJINN_LIB` or `DJINN_LIB`, or from the
directory of the installed `cargo-djinn`. The gate does not fall back to
a path under `/tmp`.

The gate checks these versions by equality, not by substring:

| tool | default pin |
|---|---|
| djinn crate | `0.1.0` |
| Lean for Djinn | `4.35.0` |
| Aeneas | `16f463e6` |
| Verus | `0.2026.10.26.d17fbd0` |

A project may override the djinn, Lean and Aeneas pins in `[djinn]` of
`rave.toml`. The Verus release is fixed, because the `vstd` pin belongs
to it: a `[djinn] verus` value other than that release is refused. The
Lean that is checked is the one named by the Aeneas bundle's
`lean-toolchain`, which is the Lean Djinn's proof project runs. The gate
ledger entry records the versions that judged the contribution, and the
sha256 of the `cargo-djinn` binary.

A Djinn project pins the proof stack it verifies with: the Aeneas bundle
(or Verus release), the Lean in that bundle's `lean-toolchain`, and the
Rust nightly Charon needs. Rave's gate for Lean projects stays on 4.36.0.
Do not mix oleans across these Lean versions. When the bundle moves,
the project's pin moves with it, by a maintainer change.

## What was run

After the third-review fixes, `cd tests && python3 -m unittest discover -s .`
ran 133 tests: 128 passed, 2 skipped, and 3 failed. The 3 failures are
`test_answered.ActionGate`, with `origin has no refs/heads/main`.
The 2 skips are `test_deps.NoSandbox` (`bwrap` is installed) and
`test_mathlib` (`RAVE_MATHLIB_PACKAGES` is unset). The Djinn module
ran 36 tests, all passed, with `cargo-djinn`, Aeneas, and Verus
installed. With those tools hidden, the same module ran 36 tests:
16 passed and 20 skipped, and none errored. Those 36 include the
earlier `double` examples and:

- Lean `incr-twice`: plan, a verified `&mut` fill, a fill that leaves the
  counter unchanged (refused), a one-increment plan whose composition is
  refused, and a composition that solves the root.
- Verus `incr-all-verus`: the plan is checked against `incr`'s `&mut`
  contract, a plan that leaves an element unchanged is refused, a plan
  that increments twice is refused, a fill that leaves the counter
  unchanged is refused, and the composition solves the root.
- Lean `distinct-sum`: plan, verified `dedup` and `sum` fills, an empty
  `dedup` fill refused, and a composition that solves the root.
- Root fills of `swap_pair` and `flip` on both backends, and a Lean
  `swap_pair` fill that does not swap, refused.
- The placeholder rewrite of `incr` beside `incr_all`.
- Gate-written manifests: another `spec` file, a vendored `djinn`, a
  single-quoted `verus`, and a `vstd` path dependency are overridden.
- A `build.rs` that writes outside the crate is refused, and the file
  does not appear. A confined command cannot write a host path outside
  the crate.
- Two-level `quadruple`: a `double` composition is the child solution of
  the parent composition, and the root is solved.
- Linking `Spec.double` binds the fill the composition named. Excising
  that fill removes the composition and un-solves the root.
- A missing `cargo-djinn` is recorded as `gate_error`, not as a refusal.
- A pending plan can be retired by the account that sent it, and its
  children leave the work list. Another account's retirement is refused.
- The `aeneas` profile is applied when contributions are read back.
- A fill crate keeps the solution and the proofs, and drops a
  contributor `rust-toolchain.toml`.
- The sandbox read list does not include the home directory, all of
  `~/.cache`, or `~/.cargo` itself.
- A refused fill returns the verifier log. An accepted composition
  leaves `log_tail` empty and sets no `errors`.
- A missing tool is `gate_error` even when the tools are not installed.

The original distinct-sum specification was not lowered on Verus: Djinn
rejects `nodup(&t);`. Generic user types were not tried. The trait
encoding was checked by hand on `double`/`add`, not through the gate.
`Spec/` roots are not translated: a pull request cannot change `Spec/`.

