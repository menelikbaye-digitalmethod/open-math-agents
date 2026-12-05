import Mathlib

/-!
# A292084: a(n) = least prime p such that 2*p + 1 equals (2*n - 1)*q where q is a prime, or 0 if no such p exists.

Source: https://oeis.org/A292084
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A292084 (Arkadiusz Wesolowski, Sep 08 2017):
Conjecture: 7 <= a(n) <= 4*n^2 - 5*n + 1 for n > 1.

Conventions:
* The sequence has offset 1 (data 0, 7, 7, 17, 13, 71, 19, 37, 59, 47, 31, 149, ...).
* a(n) is the least prime p with 2p + 1 = (2n - 1)*q for a prime q (0 if none). For n > 1 the
  conjecture says that such a p exists with p <= 4n^2 - 5n + 1 (so the least one is at most this
  bound) and that every such p is at least 7 (so the least one is at least 7). 5n <= 4n^2 for n >=
  2, so the subtraction is not truncated.
-/

namespace OMA.S_oeis_a292084

/-- p is a prime with 2p + 1 = (2n - 1) q for a prime q. -/
def Good (n p : ℕ) : Prop := p.Prime ∧ ∃ q : ℕ, q.Prime ∧ 2 * p + 1 = (2 * n - 1) * q

/-- The conjecture recorded in A292084. -/
theorem main : ∀ n : ℕ, 1 < n → (∃ p : ℕ, Good n p ∧ p ≤ 4 * n ^ 2 - 5 * n + 1) ∧ ∀ p : ℕ,
    Good n p → 7 ≤ p := by
  sorry

end OMA.S_oeis_a292084
