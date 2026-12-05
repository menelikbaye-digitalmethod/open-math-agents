import Mathlib

/-!
# A233654: |{prime p < n: n - p = sigma(k) for some k > 0}|, where sigma(k) is the sum of all (positive) divisors of k.

Source: https://oeis.org/A233654
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A233654 (Zhi-Wei Sun, Dec 14 2013), first sentence of
part (i): Conjecture: (i) Let n > 1 be an integer. Then we have a(2*n) > 0.

Conventions:
* The sequence has offset 1 (data 0, 0, 1, 1, 1, 3, 1, 3, 3, 3, 3, 2, ...).
* sigma(k) is the sum of the divisors of k (`∑ d ∈ k.divisors, d`). a(2n) > 0 says that some prime
  p < 2n has 2n - p = sigma(k) for some k > 0 (the subtraction is not truncated since p < 2n).
  Only the first sentence of part (i) is formalized.
-/

namespace OMA.S_oeis_a233654

/-- The conjecture recorded in A233654. -/
theorem main : ∀ n : ℕ, 1 < n → ∃ p : ℕ, p.Prime ∧ p < 2 * n ∧
    ∃ k : ℕ, 0 < k ∧ 2 * n - p = ∑ d ∈ k.divisors, d := by
  sorry

end OMA.S_oeis_a233654
