# Two-level decomposition

`quadruple` is planned in terms of `double`, and `double` is planned in
terms of `add`.

1. A plan for `Spec.double` requires `Spec.add`.
2. A fill solves `Spec.add`.
3. A composition solves `Spec.double`.
4. A plan for `Spec.quadruple` requires `Spec.double`.
5. A composition of `Spec.quadruple` names that `double` composition, not a
   fill. The gate reassembles the child composition and re-verifies the
   parent crate.

The parent stays open until step 5. Excising the `add` fill removes both
compositions, because each composition imports the solution it was
verified with.
