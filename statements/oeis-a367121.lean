import Mathlib

/-!
# A367121: Place n points in general position on each side of a square, and join every pair of the 4*n+4 boundary points by a chord; sequence gives number of regions in the resulting planar graph.

Source: https://oeis.org/A367121

Conjecture: a(n) = (17/2)*n^4 + 19*n^3 + (43/2)*n^2 + 14*n + 4.

Conventions: offset 0. The definition uses the doubled polynomial divided by 2; the numerator is always even.
-/

namespace OMA.S_oeis_a367121

/-- Closed form `a(n) = (17n^4 + 38n^3 + 43n^2 + 28n + 8) / 2`. -/
def a (n : ℕ) : ℕ := (17*n^4 + 38*n^3 + 43*n^2 + 28*n + 8) / 2

/-- The conjectured closed form. -/
theorem main : ∀ n : ℕ, (a n : ℚ) = (17/2) * (n:ℚ)^4 + 19 * (n:ℚ)^3 + (43/2) * (n:ℚ)^2 + 14 * (n:ℚ) + 4 := by
  sorry

end OMA.S_oeis_a367121
