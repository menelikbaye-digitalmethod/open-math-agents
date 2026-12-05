import Mathlib

/-!
# A295169: a(n) = smallest number k with n prime factors such that (2d)^2 + (k/d)^2 is prime for every d | k.

Source: https://oeis.org/A295169
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A295169 (Thomas Ordowski, Nov 16 2017): Conjecture: the
sequence is infinite.

Conventions:
* The sequence has offset 0 (data 1, 3, 65, 5757, ...).
* The sequence is infinite when a(n) exists for every n >= 0, i.e. when for every such n there is
  a positive integer k with n prime factors such that (2d)^2 + (k/d)^2 is prime for every divisor
  d of k (a smallest such k then exists).
* The number of prime factors is counted with multiplicity (the length of `Nat.primeFactorsList
  k`); the entry notes that such k is squarefree, so counting distinct prime factors gives the
  same condition. The division k/d is exact.
-/

namespace OMA.S_oeis_a295169

/-- The conjecture recorded in A295169. -/
theorem main : ∀ n : ℕ, 0 ≤ n → ∃ k : ℕ, 0 < k ∧ k.primeFactorsList.length = n ∧
    ∀ d : ℕ, d ∣ k → ((2 * d) ^ 2 + (k / d) ^ 2).Prime := by
  sorry

end OMA.S_oeis_a295169
