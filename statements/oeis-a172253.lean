import Mathlib

/-!
# OEIS A172253: exponents k with squarefree kernel of 9^k (9^k - 1) equal to 3 (9^k - 1)/4

Source: https://oeis.org/A172253
Credit: Sudharsan Rajendiran

A172253 lists the numbers `k ≥ 1` such that the squarefree kernel of `9^k * (9^k - 1)` equals
`3 * (9^k - 1) / 4`. Artur Jasinski conjectured that this sequence is infinite. We state that the
set of such `k` is infinite.

Conventions: the squarefree kernel (radical, A007947) of `n` is the product of the distinct primes
dividing `n`; the division `3 * (9^k - 1) / 4` is natural-number division, which is exact since
`8` divides `9^k - 1`.
-/

namespace OMA.S_oeis_a172253

/-- The squarefree kernel (radical) of `n`: the product of its distinct prime factors (A007947). -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The defining property of A172253: the squarefree kernel of `9^k * (9^k - 1)` is
`3 * (9^k - 1) / 4`. -/
def IsTerm (k : ℕ) : Prop :=
  1 ≤ k ∧ rad (9 ^ k * (9 ^ k - 1)) = 3 * (9 ^ k - 1) / 4

/-- Jasinski's conjecture: A172253 is infinite. -/
theorem main : Set.Infinite {k : ℕ | IsTerm k} := by
  sorry

end OMA.S_oeis_a172253
