import Mathlib

/-!
# Uniform ellipticity does not control the full Sobolev norm on the line

Source: https://mathoverflow.net/questions/250894
Credit: @marcusbuffett
-/

open MeasureTheory
open scoped ContDiff ENat

namespace OMA.S_mo_250894

/-- Take the domain to be the real line and the coefficient matrix
to be the constant one-by-one identity. It is bounded and uniformly
elliptic, yet its squared energy cannot bound the square of the
usual inhomogeneous Sobolev norm, even on smooth test functions. -/
theorem main :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      (∫ x, u x ^ 2) + (∫ x, deriv u x ^ 2) ≤ C * (∫ x, deriv u x ^ 2) := by
  sorry

end OMA.S_mo_250894
