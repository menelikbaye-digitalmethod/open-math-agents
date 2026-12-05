import Mathlib

/-!
# OEIS A117769: Lucas numbers whose product of digits is a Fibonacci number

Source: https://oeis.org/A117769
Credit: Sudharsan Rajendiran

A117769 lists the Lucas numbers (A000204) for which the product of the decimal digits is a Fibonacci number.
The OEIS entry conjectures that all terms `> 18` have a 0 digit (i.e. are in A011540). We state:
for every index `k`, if the Lucas number `x` with index `k` satisfies `x > 18` and its product of
digits is a Fibonacci number, then 0 is one of its decimal digits.

Conventions: Lucas numbers `L(0) = 2`, `L(1) = 1`, `L(k+2) = L(k+1) + L(k)` (A000032; the value 2 is below the bound and irrelevant); the product of digits of `x` is `(Nat.digits 10 x).prod`; a Fibonacci number is
`Nat.fib j` for some `j`.
-/

namespace OMA.S_oeis_a117769

/-- The Lucas numbers `L(0) = 2`, `L(1) = 1`, `L(k+2) = L(k+1) + L(k)`. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | k + 2 => lucas (k + 1) + lucas k

/-- `x` is a Fibonacci number. -/
def IsFib (x : ℕ) : Prop := ∃ j : ℕ, x = Nat.fib j

theorem main :
    ∀ k : ℕ, 18 < lucas k → IsFib (Nat.digits 10 (lucas k)).prod → 0 ∈ Nat.digits 10 (lucas k) := by
  sorry

end OMA.S_oeis_a117769
