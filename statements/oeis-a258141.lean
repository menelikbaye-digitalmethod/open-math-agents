import Mathlib

/-!
# A258141: Number of ways to write n as p^2 + q with p, q and 2*p + 3 all prime.

Source: https://oeis.org/A258141
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A258141 (Zhi-Wei Sun, May 22 2015): Conjecture: For any
integer n > 0, we have a(n+r) > 0 for some r = 0,1,2,3,4,5.

Conventions:
* The sequence has offset 1 (data 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, ...).
* a(m) > 0 says that m = p^2 + q with p, q and 2*p + 3 all prime.
-/

namespace OMA.S_oeis_a258141

/-- The conjecture recorded in A258141. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧
    n + r = p ^ 2 + q := by
  sorry

end OMA.S_oeis_a258141
