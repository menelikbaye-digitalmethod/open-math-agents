import Mathlib

/-!
# A171751: Maximum k with 1 <= k <= n such that nk + 1 is prime (or 0 if no such prime exists).

Source: https://oeis.org/A171751
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A171751 (Rick L. Shepherd, Dec 17 2009): It is
conjectured that nonzero terms exist for each n: see A089727, the main entry.

Conventions:
* The sequence has offset 1 (data 1, 2, 2, 4, 2, 6, 6, 5, 8, 10, 8, 9, ...).
* a(n) is nonzero when some k with 1 <= k <= n and n*k + 1 prime exists. The statement is for all
  n >= 1 (the offset).
-/

namespace OMA.S_oeis_a171751

/-- The conjecture recorded in A171751. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  sorry

end OMA.S_oeis_a171751
