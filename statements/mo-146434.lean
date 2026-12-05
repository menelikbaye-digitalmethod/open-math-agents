import Mathlib

/-!
The question concerns Gauss's arithmetic-geometric mean: a₀ = x, g₀ = y, aₙ₊₁ = (aₙ + gₙ)/2,
gₙ₊₁ = √(aₙgₙ), both converging to AGM(x, y). This file states the inequality that drives that
convergence, for x, y ≥ 0: √(xy) ≤ (x + y)/2, so after one step g₁ ≤ a₁.

Source: https://mathoverflow.net/questions/146434
-/

namespace OMA.S_mo_146434

/-- The geometric mean of two nonnegative reals is at most their arithmetic mean. -/
theorem main : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → Real.sqrt (x * y) ≤ (x + y) / 2 := by
  sorry

end OMA.S_mo_146434
