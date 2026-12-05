import Mathlib

/-!
# Decomposition of the Orlicz norm into sequential norm

Source: https://mathoverflow.net/questions/381709

The question asks for the Luxemburg-norm analogue of the dyadic decomposition of
the Lᵖ norm. For a measurable u, let dₙ be the measure of the set where
2ⁿ ≤ |u| < 2ⁿ⁺¹. The sequential expression is the infimum of the positive
scales λ for which the sum of φ(2ⁿ / λ) dₙ over all integers n is at most one.
The theorem gives the same comparison factors as in the question.

Formalization notes:
* Euclidean space carries Lebesgue measure.
* The Young function is specified on the nonnegative real axis, with value zero
  at zero. The two ratio limits and monotonicity of φ(x) / x are as in the source.
  Eventual positivity makes the reciprocal ratio defined near infinity.
* Both modulars take values in the extended nonnegative reals, so infinite
  integrals and sums are allowed before imposing the sublevel condition.
  The infima are over positive real scales.
* A zero value lies in no dyadic band and contributes zero to the integral.
  In the Lᵖ case φ(t) = tᵖ, the sequence modular is λ⁻ᵖ times the sum in
  the source, and its sublevel infimum gives the stated sequence expression.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_381709

def band {α : Type*} (u : α → ℝ) (n : ℤ) : Set α :=
  {x | (2 : ℝ) ^ n ≤ |u x| ∧ |u x| < (2 : ℝ) ^ (n + 1)}

noncomputable def modular {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : ℝ → ℝ) (u : α → ℝ) (scale : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (φ (|u x| / scale)) ∂μ

noncomputable def sequenceModular {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (φ : ℝ → ℝ) (u : α → ℝ) (scale : ℝ) : ℝ≥0∞ :=
  ∑' n : ℤ, ENNReal.ofReal (φ ((2 : ℝ) ^ n / scale)) * μ (band u n)

noncomputable def gauge (J : ℝ → ℝ≥0∞) : ℝ :=
  sInf {scale : ℝ | 0 < scale ∧ J scale ≤ 1}

theorem main : ∀ (d : ℕ) (φ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ),
    φ 0 = 0 →
    ContinuousOn φ (Ici 0) →
    MonotoneOn φ (Ici 0) →
    ConvexOn ℝ (Ici 0) φ →
    MonotoneOn (fun x => φ x / x) (Ioi 0) →
    Tendsto (fun x => φ x / x) (nhdsWithin 0 (Ioi 0)) (nhds 0) →
    (∀ᶠ x in atTop, 0 < φ x) →
    Tendsto (fun x => x / φ x) atTop (nhds 0) →
    Measurable u →
    (∃ scale > 0, modular volume φ u scale < ∞) →
    gauge (modular volume φ u) / 2 ≤ gauge (sequenceModular volume φ u) ∧
    gauge (sequenceModular volume φ u) ≤ gauge (modular volume φ u) := by
  sorry

end OMA.S_mo_381709
