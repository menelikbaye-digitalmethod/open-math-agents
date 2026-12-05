import Mathlib

/-!
# OEIS A396354

The number of unsatisfiable 3-SAT formulas with `n` variables and 4 clauses
in the multiset clause model.

Conjecture:
`a(n) = n * (16*n^6 + 48*n^5 + 340*n^4 + 180*n^3 + 2818*n^2 - 10011*n + 6789) / 18`
for `n ≥ 1`.
-/

namespace OMA.S_oeis_a396354

/-- The conjectured number of unsatisfiable 4-clause 3-SAT formulas. -/
def a (n : ℕ) : ℤ :=
  (n : ℤ) * (16 * n ^ 6 + 48 * n ^ 5 + 340 * n ^ 4 + 180 * n ^ 3 +
    2818 * n ^ 2 - 10011 * n + 6789) / 18

theorem main : ∀ n : ℕ, 1 ≤ n →
    a n = (n : ℤ) * (16 * n ^ 6 + 48 * n ^ 5 + 340 * n ^ 4 + 180 * n ^ 3 +
      2818 * n ^ 2 - 10011 * n + 6789) / 18 := by
  sorry

end OMA.S_oeis_a396354
