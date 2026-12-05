import Mathlib
/-! # Log of heat kernel for positive time
Source: https://mathoverflow.net/questions/184228

On the Euclidean line (generator one half of the Laplacian), the logarithmic
heat kernel equals squared distance plus a time-dependent constant. At every
positive time its triangle defect is unbounded, so even an additive approximate
triangle inequality fails. -/
namespace OMA.S_mo_184228
noncomputable def heat (t x y : ℝ) : ℝ :=
  Real.exp (-((x-y)^2) / (2*t)) / Real.sqrt (2 * Real.pi * t)
noncomputable def cost (t x y : ℝ) : ℝ := -2*t * Real.log (heat t x y)
theorem main :
    (∀ t x y : ℝ, 0 < t → cost t x y = (x-y)^2 + t * Real.log (2*Real.pi*t)) ∧
    (∀ t : ℝ, 0 < t → ∀ C : ℝ, ∃ x y z : ℝ,
      cost t x z > cost t x y + cost t y z + C) := by sorry
end OMA.S_mo_184228
