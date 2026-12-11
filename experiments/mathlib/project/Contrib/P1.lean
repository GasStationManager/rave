module
public import Spec.Factor
@[expose] public section
namespace Contrib.P1
def term : Spec.Factor :=
  ⟨Nat.primeFactorsList, fun _ _ h => Nat.prime_of_mem_primeFactorsList h,
   fun _ h => Nat.prod_primeFactorsList (Nat.pos_iff_ne_zero.mp h)⟩
end Contrib.P1
