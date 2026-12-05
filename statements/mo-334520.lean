import Mathlib
/-! # Global Taylor Expansion of a Function on a Manifold with Boundary
https://mathoverflow.net/questions/334520

Test the proposed expansion on the Euclidean disk of radius R, in inward normal
coordinates (t, θ). A smooth radial profile in t vanishing near the center
or constant there gives a smooth function on the whole disk. The polar area
density after angular integration is 2π(R-t), and the boundary length is 2πR.
-/
namespace OMA.S_mo_334520
open MeasureTheory
theorem main : ∀ R : ℝ, 0 < R → ∀ F : ℝ → ℝ, ContDiff ℝ ⊤ F →
    (∃ a : ℝ, 0 < a ∧ a < R ∧ ∀ t ∈ Set.Icc a R, F t = F R) →
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ R ∧ ∀ ε ∈ Set.Ioo 0 δ,
      |(∫ t in (0:ℝ)..ε, 2 * Real.pi * (R-t) * F t) -
        2 * Real.pi * R * (ε * F 0 + ε^2 / 2 * deriv F 0)| ≤ C * ε^3 := by sorry
end OMA.S_mo_334520
