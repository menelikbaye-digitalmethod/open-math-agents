import Mathlib

/-! # Volume entropy for manifolds with boundary?
Source: https://mathoverflow.net/questions/69395

On the universal cover use the intrinsic lifted length metric (paths are
allowed to meet the boundary) and the lifted Riemannian volume. The definition
and theorem below are stated on the resulting metric measure space, and in fact
apply to any metric measure space with eventually positive, finite ball volumes.
-/

namespace OMA.S_mo_69395

open MeasureTheory Filter

/-- Upper volume entropy at a center, permitting infinite growth. -/
noncomputable def volumeEntropy {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (x : X) : EReal :=
  limsup (fun r : ℝ => ((Real.log (μ (Metric.ball x r)).toReal / r : ℝ) : EReal)) atTop

theorem main : ∀ {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X),
    (∀ x : X, ∀ᶠ r : ℝ in atTop, 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤) →
    ∀ x y : X, volumeEntropy μ x = volumeEntropy μ y := by sorry

end OMA.S_mo_69395
