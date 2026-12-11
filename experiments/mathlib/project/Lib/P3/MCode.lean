module
public import Mathlib
public import Spec.Report
@[expose] public section
namespace Lib.P3.MCode
open Finset

/-- Own code over Mathlib's types. -/
structure Stats where
  seen : Finset ℕ
  total : ℚ
deriving DecidableEq

def Stats.add (s : Stats) (n : ℕ) : Stats := ⟨insert n s.seen, s.total + 1 / (n + 1 : ℚ)⟩

def harmonic (n : ℕ) : Stats := (List.range n).foldl Stats.add ⟨∅, 0⟩

def collatz : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + collatz fuel (if n % 2 = 0 then n / 2 else 3 * n + 1)

def primesBelow (n : ℕ) : List ℕ := (List.range n).filter Nat.Prime

theorem collatz_zero (n : ℕ) : collatz 0 n = 0 := by simp [collatz]

def modPow (a k : ℕ) : ZMod 1000003 := (a : ZMod 1000003) ^ k

def swap : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
def m : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 3, 4]

def report (args : List String) : List String :=
  let n := args.length
  [ s!"factors {Nat.primeFactorsList 360360}",
    s!"sum {∑ i ∈ range (n + 10), i ^ 2}",
    s!"choose {Nat.choose 30 12} fib {Nat.fib 60} fact {Nat.factorial 15}",
    s!"digits {Nat.digits 10 (1234 + n)} {Nat.digits 2 37}",
    s!"zmod {(modPow 3 (100 + n)).val} {((5 : ZMod 7)⁻¹).val}",
    s!"rat {(2 / 3 + 1 / 6 : ℚ)} {(harmonic (6 + n)).total} {(harmonic 6).seen.card}",
    s!"totient {Nat.totient 36} divisors {(Nat.divisors 60).sort (· ≤ ·)}",
    s!"primes {primesBelow 40}",
    s!"gcd {Nat.gcd 462 1071} {Int.gcd (-48) 18} lcm {Nat.lcm 4 6} xgcd {Nat.xgcd 240 46}",
    s!"sqrt {Nat.sqrt 1000000007} log {Nat.log 2 1000000} minFac {Nat.minFac 1000001}",
    s!"matrix {(m * swap) 0 0} {(m * swap) 1 0} det {m.det} trace {m.trace}",
    s!"multiset {(({3, 1, 2} : Multiset ℕ) + {5, 4}).sort (· ≤ ·)}",
    s!"finset {((range 20).filter (· % 3 = 1)).sum id} {(range 5).powerset.card}",
    s!"collatz {collatz 1000 27} {collatz 1000 (97 + n)}",
    s!"perm {decide (List.Perm [1, 2, 3] [3, 1, 2])} sorted {[5, 3, 8, 1].mergeSort (· ≤ ·)}",
    s!"int {Int.natAbs (-7)} {(-7 : ℤ) / 2} {(-7 : ℤ) % 2} {Int.toNat (-3)} {Int.sign (-9)}",
    s!"bits {Nat.bits 10} size {Nat.size 1000} pair {Nat.pair 3 4} unpair {Nat.unpair 40}",
    s!"args {args.reverse}" ]
end Lib.P3.MCode
