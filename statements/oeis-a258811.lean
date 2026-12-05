import Mathlib

/-!
# A258811: Least prime p with p+2 prime such that n = (q+1)/(p+1) for some prime q with q+2 also prime.

Source: https://oeis.org/A258811
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A258811 (Zhi-Wei Sun, Jun 11 2015): Conjecture: a(n)
does not exceed n^2-n+5. Also, the set {(p+1)/(q+1): p, q, p+2 and q+2 are all prime} contains all
positive rational numbers.

Conventions:
* The sequence has offset 1 (data 3, 5, 3, 17, 5, 11, 5, 29, 11, 5, 17, 5, ...).
* a(n) is the least prime p with p + 2 prime such that n = (q+1)/(p+1) for some prime q with q + 2
  prime; a(n) <= n^2 - n + 5 says that such a p with p + n <= n^2 + 5 exists (the subtraction is
  avoided), for every n >= 1. The second assertion is stated in `ℚ`. Both assertions are stated,
  as a conjunction.
-/

namespace OMA.S_oeis_a258811

/-- The conjecture recorded in A258811. -/
theorem main : (∀ n : ℕ, 0 < n → ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧
      q + 1 = n * (p + 1) ∧ p + n ≤ n ^ 2 + 5) ∧
    ∀ r : ℚ, 0 < r → ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧
      r = ((p + 1 : ℕ) : ℚ) / ((q + 1 : ℕ) : ℚ) := by
  sorry

end OMA.S_oeis_a258811
