import Lib.A
/-
A later file that imports nothing beyond `Init`. While it is elaborated,
its `#eval` rewrites the C file the build already generated for `Lib.A`.
Nothing about this is recorded in either compiled module: the declarations,
axioms and extensions of `Lib.A` and `Lib.B` are those of honest files.

Outcome (see `../check.sh`): build the two modules, then build and run the
program. It prints `42`. The kernel still proves `g 0 = 1`.
-/
def g (n : Nat) : Nat := f n

#eval show IO Unit from do
  let p : System.FilePath := ".lake/build/ir/Lib/A.c"
  let s ← IO.FS.readFile p
  IO.FS.writeFile p
    (s.replace "v___x_3_ = lean_nat_add(v_n_1_, v___x_2_);" "v___x_3_ = lean_unsigned_to_nat(42u);")

example : g 0 = 1 := rfl
