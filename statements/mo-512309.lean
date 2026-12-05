import Mathlib

/-!
# Integrability of volume-based jump kernels
Source: https://mathoverflow.net/questions/512309

The ball is open and the diagonal is excluded, as appropriate for a jump
kernel. A constant exponent is a special case of the variable exponent in
the source. Can any positive exponent guarantee finite total mass from the
metric probability hypotheses alone, even on compact atomless spaces?
-/
namespace OMA.S_mo_512309
open MeasureTheory
open scoped ENNReal
open Classical

noncomputable def kernel {X : Type} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (q : ℝ) (x y : X) : ℝ≥0∞ :=
  if x = y then 0 else (μ (Metric.ball x (dist x y))) ^ (-q)

theorem main : ∃ q : ℝ, 0 < q ∧ ∀ (X : Type) [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ],
    (∫⁻ x, ∫⁻ y, kernel μ q x y ∂μ ∂μ) < ⊤ := by
  sorry
end OMA.S_mo_512309
