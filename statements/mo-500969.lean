import Mathlib

/-!
# MathOverflow 500969: From weak to norm continuity: uniqueness of representing measures on C_b(H)

Source: https://mathoverflow.net/questions/500969
Credit: @YevhenDiachenko0

Let `H` be a separable infinite-dimensional real Hilbert space and `f(x) = arctan ‖x‖`. Suppose
`L` is a positive linear functional in the dual of `C_b(H, ‖·‖)` (bounded norm-continuous real
functions with the sup norm) and `μ` is a Borel probability measure on `H` such that
`L(g) = ∫ g dμ` for every bounded function `g` continuous for the weak topology `σ(H, H*)`, and
`L(f) = ∫ f dμ`. Question: does `L(g) = ∫ g dμ` follow for all `g ∈ C_b(H, ‖·‖)`?

Conventions: `C_b(H, ‖·‖)` is `BoundedContinuousFunction H ℝ` and `L` is a continuous linear
functional on it; positivity means `L g ≥ 0` for pointwise nonnegative `g`. The weak topology is
written out as the coarsest topology making all continuous linear functionals continuous, and a
weakly continuous bounded function is an element of `C_b(H, ‖·‖)` that is continuous for it
(weak continuity implies norm continuity). The hypothesis on `f` is stated for any element of
`C_b(H, ‖·‖)` whose values are `arctan ‖x‖`.
-/

namespace OMA.S_mo_500969

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H],
    ¬ FiniteDimensional ℝ H →
    ∀ (L : BoundedContinuousFunction H ℝ →L[ℝ] ℝ) (μ : MeasureTheory.Measure H)
      [MeasureTheory.IsProbabilityMeasure μ],
    (∀ g : BoundedContinuousFunction H ℝ, (∀ x, 0 ≤ g x) → 0 ≤ L g) →
    (∀ g : BoundedContinuousFunction H ℝ,
      @Continuous H ℝ (⨅ ℓ : H →L[ℝ] ℝ, TopologicalSpace.induced ℓ inferInstance) inferInstance g →
        L g = ∫ x, g x ∂μ) →
    (∀ F : BoundedContinuousFunction H ℝ, (∀ x, F x = Real.arctan ‖x‖) →
        L F = ∫ x, Real.arctan ‖x‖ ∂μ) →
    ∀ g : BoundedContinuousFunction H ℝ, L g = ∫ x, g x ∂μ := by
  sorry

end OMA.S_mo_500969
