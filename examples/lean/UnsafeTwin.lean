/-! Compiled code that differs from the checked definition, using no
attribute. For every recursive function `f` Lean keeps an unsafe copy
`f._unsafe_rec`, and the compiler generates code from the copy. Written by
hand next to a function that is not recursive, the copy replaces it at run
time while the kernel still sees the original.
Expected: the `example` is accepted (the kernel proves `f 0 = 1`), and
  42
The gate refuses this: `rave-probe` has the kernel check each copy against
the function's unfolding lemma (DESIGN.md §6.6). -/

def f (n : Nat) : Nat := n + 1
unsafe def f._unsafe_rec (_ : Nat) : Nat := 42

example : f 0 = 1 := rfl
#eval f 0
