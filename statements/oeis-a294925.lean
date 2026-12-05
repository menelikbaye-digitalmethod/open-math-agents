import Mathlib

/-!
# A294925: a(n) is the smallest number k with n prime factors such that p + k/p is prime for every prime p | k.

Source: https://oeis.org/A294925
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A294925 (Thomas Ordowski, Nov 11 2017): Conjecture: the
sequence is infinite.

Conventions:
* The sequence has offset 1 (data 2, 6, 30, 210, 15810, 292110, 16893030, 984016110, 17088913842,
  2446241358990, 1098013758964122, ...).
* The sequence is infinite when a(n) exists for every n >= 1, i.e. when for every such n there is
  a positive integer k with n prime factors such that p + k/p is prime for every prime p dividing
  k (a smallest such k then exists).
* The number of prime factors is counted with multiplicity (the length of `Nat.primeFactorsList
  k`); the entry notes that such k is squarefree, so counting distinct prime factors gives the
  same condition. The division k/d is exact.
-/

namespace OMA.S_oeis_a294925

/-- The conjecture recorded in A294925. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 0 < k ∧ k.primeFactorsList.length = n ∧
    ∀ p : ℕ, p.Prime → p ∣ k → (p + k / p).Prime := by
  sorry

end OMA.S_oeis_a294925
