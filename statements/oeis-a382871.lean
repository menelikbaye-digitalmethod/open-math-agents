import Mathlib

/-!
# A382871: Number of ways to partition distinct prime numbers into two disjoint sets such that the sum of each set equals n.

Source: https://oeis.org/A382871
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A382871 (Seiichi Manyama, Apr 09 2025): Conjecture:
a(n) > 0 for n > 27.

Conventions:
* The sequence has offset 0 (data 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, ...).
* a(n) > 0 says that there are two disjoint finite sets S and T of primes whose elements both sum
  to n.
-/

namespace OMA.S_oeis_a382871

/-- The conjecture recorded in A382871. -/
theorem main : ∀ n : ℕ, 27 < n → ∃ S T : Finset ℕ, Disjoint S T ∧
    (∀ p ∈ S, p.Prime) ∧ (∀ p ∈ T, p.Prime) ∧
    ∑ p ∈ S, p = n ∧ ∑ p ∈ T, p = n := by
  sorry

end OMA.S_oeis_a382871
