import Mathlib

/-!
# A275001: Expansion of 1/(1 - Sum_{k>=1} x^(prime(k)^2)).

Source: https://oeis.org/A275001
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A275001 (Ilya Gutkovskiy, Dec 24 2016), Conjecture(1):
Conjecture(1): every number > 23 is the sum of at most 8 squares of primes.

Conventions:
* The sequence has offset 0 (data 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, ...).
* `A sum of at most 8 squares of primes` says that n = p_1^2 + ... + p_k^2 for some k <= 8 and
  primes p_1, ..., p_k (given by a function p : Fin k -> ℕ).
-/

namespace OMA.S_oeis_a275001

/-- The conjecture recorded in A275001. -/
theorem main : ∀ n : ℕ, 23 < n → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ,
    (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  sorry

end OMA.S_oeis_a275001
