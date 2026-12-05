import Mathlib

/-!
# A295124: a(n) = smallest number k with n prime factors such that 2d + k/d is prime for every d | k.

Source: https://oeis.org/A295124
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A295124 (Thomas Ordowski, Nov 15 2017): Conjecture: the
sequence is infinite.

Conventions:
* The sequence has offset 0 (data 1, 3, 15, 105, 93081, ...).
* The sequence is infinite when a(n) exists for every n >= 0, i.e. when for every such n there is
  a positive integer k with n prime factors such that 2d + k/d is prime for every divisor d of k
  (a smallest such k then exists).
* The number of prime factors is counted with multiplicity (the length of `Nat.primeFactorsList
  k`); the entry notes that such k is squarefree, so counting distinct prime factors gives the
  same condition. The division k/d is exact.
-/

namespace OMA.S_oeis_a295124

/-- The conjecture recorded in A295124. -/
theorem main : ∀ n : ℕ, 0 ≤ n → ∃ k : ℕ, 0 < k ∧ k.primeFactorsList.length = n ∧
    ∀ d : ℕ, d ∣ k → (2 * d + k / d).Prime := by
  sorry

end OMA.S_oeis_a295124
