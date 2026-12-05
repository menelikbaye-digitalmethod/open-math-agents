import Mathlib

/-!
# A241427: Smallest prime of the form n^k - k^n for some k, or 0 if no such prime exists.

Source: https://oeis.org/A241427
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A241427 (Derek Orr, Aug 08 2014): Conjecture: a(n) > 0
for all n not in A097764.

Conventions:
* The sequence has offset 2 (data 7, 2, 3, 6102977801, 5, 79792265017612001, 7, 2486784401, ...).
* A097764 is the set of numbers (k*p)^p with p prime and k >= 1. a(n) > 0 says that n^k - k^n is a
  prime for some k; the difference is formed in ℕ with k^n < n^k required, so that it is the true
  (positive) difference.
* The range is n >= 2 (the offset).
-/

namespace OMA.S_oeis_a241427

/-- The conjecture recorded in A241427. -/
theorem main : ∀ n : ℕ, 2 ≤ n → (¬ ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧ n = (k * p) ^ p) →
    ∃ k : ℕ, k ^ n < n ^ k ∧ (n ^ k - k ^ n).Prime := by
  sorry

end OMA.S_oeis_a241427
