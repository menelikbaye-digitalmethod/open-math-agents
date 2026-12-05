import Mathlib

/-!
# MathOverflow 96538: resampling over Bowen balls

Source: https://mathoverflow.net/questions/96538
-- Credit: @max-otc

Let `T` be a homeomorphism of a compact metric space `X`, `μ` an ergodic invariant Borel
probability measure, and `A` a set of positive measure. With the Bowen ball
`B(x,n,δ) = {y | d(T^i x, T^i y) < δ for 0 ≤ i < n}`, put
`f_n(x) = μ(A ∩ B(x,n,δ)) / μ(B(x,n,δ))`.

The asker hopes for the shift-space conclusion, where `∫ f_n dμ = μ(A)`, to hold in general,
i.e. that resampling inside Bowen balls gives a distribution similar to `μ`. The claim
stated here is that for every fixed `δ > 0`, `∫ f_n dμ → μ(A)` as `n → ∞`. The answer argues
that this should not be expected.

Conventions: `μ(B(x,n,δ))` is taken as a real number via `ENNReal.toReal`, and the ratio is
Lean's real division (value `0` when the denominator is `0`, which happens only on a
`μ`-null set of `x`).
-/

namespace OMA.S_mo_96538

/-- The Bowen ball `B(x,n,δ) = {y | d(T^i x, T^i y) < δ for 0 ≤ i < n}`. -/
def bowenBall {X : Type} [MetricSpace X] (T : X → X) (n : ℕ) (δ : ℝ) (x : X) : Set X :=
  {y | ∀ i : ℕ, i < n → dist (T^[i] x) (T^[i] y) < δ}

/-- `f_n(x) = μ(A ∩ B(x,n,δ)) / μ(B(x,n,δ))`. -/
noncomputable def f {X : Type} [MetricSpace X] [MeasurableSpace X]
    (T : X → X) (μ : MeasureTheory.Measure X) (A : Set X) (δ : ℝ) (n : ℕ) (x : X) : ℝ :=
  (μ (A ∩ bowenBall T n δ x)).toReal / (μ (bowenBall T n δ x)).toReal

theorem main :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      (T : X ≃ₜ X) (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ],
      Ergodic (⇑T) μ →
      ∀ A : Set X, MeasurableSet A → 0 < μ A →
      ∀ δ : ℝ, 0 < δ →
        Filter.Tendsto (fun n : ℕ => ∫ x, f (⇑T) μ A δ n x ∂μ) Filter.atTop
          (nhds (μ A).toReal) := by
  sorry

end OMA.S_mo_96538
