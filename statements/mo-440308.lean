import Mathlib

/-!
# Local maxima of sums of Gaussians in several dimensions are strict

Source: https://mathoverflow.net/questions/440308
Credit: @petepp2

For points `x₁, …, xₙ ∈ ℝᵖ` let `fₙ(x) = ∑ᵢ exp(-‖x - xᵢ‖²)`. In dimension one every local maximum
of `fₙ` is strict (critical points are isolated by analyticity). The question asks to prove (or
disprove) the same in higher dimensions.

We state the positive answer for `n ≥ 1` points (for `n = 0` the function is constant).
-/

namespace OMA.S_mo_440308

/-- The sum of Gaussians centred at the points `x`. -/
noncomputable def gaussSum {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i, Real.exp (-‖y - x i‖ ^ 2)

/-- MathOverflow 440308: every local maximum of a nonempty sum of Gaussians in `ℝᵖ` is strict. -/
theorem main : ∀ (p n : ℕ), 1 ≤ n → ∀ (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : EuclideanSpace ℝ (Fin p)), IsLocalMax (gaussSum x) y →
      ∀ᶠ z in nhdsWithin y {y}ᶜ, gaussSum x z < gaussSum x y := by
  sorry

end OMA.S_mo_440308
