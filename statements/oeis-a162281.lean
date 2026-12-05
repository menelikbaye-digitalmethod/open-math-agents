import Mathlib

/-!
# OEIS A162281: every composite number appears

Source: https://oeis.org/A162281
Credit: @max-otc

Claim: every composite number appears as sigma_0(n) for some n in A162279 (Max Alekseyev's conjecture).
A162279 is the set of numbers n that are the smallest of at least two positive integers with the same pair (sigma_0, sigma).
Conventions: n ranges over positive integers; composite means m > 1 and m not prime.
-/

namespace OMA.S_oeis_a162281

/-- Two positive integers have the same number of divisors and the same sum of divisors. -/
def SamePair (n k : ℕ) : Prop :=
  n.divisors.card = k.divisors.card ∧ ∑ d ∈ n.divisors, d = ∑ d ∈ k.divisors, d

/-- Membership in A162279: n is the least element of its (sigma_0, sigma) class, and the class has another element. -/
def InA162279 (n : ℕ) : Prop :=
  0 < n ∧ (∀ k, 0 < k → k < n → ¬ SamePair n k) ∧ ∃ k, n < k ∧ SamePair n k

/-- Every composite number m equals sigma_0(n) for some n in A162279. -/
theorem main : ∀ m : ℕ, 1 < m → ¬ m.Prime → ∃ n, InA162279 n ∧ n.divisors.card = m := by
  sorry

end OMA.S_oeis_a162281
