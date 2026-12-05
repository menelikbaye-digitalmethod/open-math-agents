import Mathlib

namespace OMA.S_mo_402826

open MeasureTheory Metric
open scoped ContDiff

/-- For the open unit ball `Ω = Metric.ball 0 1` in `ℝ^n` (`n ≥ 1`), let `𝒟` be the set of
continuous functions `f : ℝ^n → ℝ` on `Ω` that are differentiable almost everywhere on `Ω`
with `‖fderiv ℝ f x‖ ≤ 1` wherever `f` is differentiable in `Ω`. Then the normalized
supremum-infimum distance `(μ(Ω))⁻¹ * sup_{f ∈ 𝒟} inf_{g ∈ C^∞(Ω)} ∫_Ω ‖∇f - ∇g‖ dμ`
equals `0` when `n = 1` and `1` when `n ≥ 2`. -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
      let E := EuclideanSpace ℝ (Fin n)
      let Ω : Set E := Metric.ball 0 1
      let 𝒟 : Set (E → ℝ) :=
        { f | ContinuousOn f Ω ∧ (∀ᵐ x ∂(volume.restrict Ω), DifferentiableAt ℝ f x) ∧
              ∀ x ∈ Ω, DifferentiableAt ℝ f x → ‖fderiv ℝ f x‖ ≤ 1 }
      (volume Ω)⁻¹ *
        ⨆ f ∈ 𝒟, ⨅ g ∈ { g : E → ℝ | ContDiffOn ℝ ∞ g Ω },
          ∫⁻ x in Ω, ‖fderiv ℝ f x - fderiv ℝ g x‖ₑ =
        if n = 1 then 0 else 1 := by
  sorry

end OMA.S_mo_402826
