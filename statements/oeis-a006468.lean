import Mathlib

/-!
# OEIS A006468

Number of rooted planar maps with 4 faces and `n` vertices and no isthmuses.
The generating function is `-x * (x^3 - 4*x^2 + 2*x + 5) / (x - 1)^7`.
The equivalent formula is
`a(n) = n * (n+1) * (n+2) * (2*n^3 + 33*n^2 + 142*n + 123) / 360`.

Conjecture:
The formula holds for every `n ≥ 1`.
-/

namespace OMA.S_oeis_a006468

/-- The closed-form sequence from the OEIS entry. -/
def a (n : ℕ) : ℕ :=
  n * (n + 1) * (n + 2) * (2 * n ^ 3 + 33 * n ^ 2 + 142 * n + 123) / 360

theorem main : ∀ n : ℕ, 1 ≤ n →
    a n = n * (n + 1) * (n + 2) * (2 * n ^ 3 + 33 * n ^ 2 + 142 * n + 123) / 360 := by
  sorry

end OMA.S_oeis_a006468
