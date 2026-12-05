import Mathlib

namespace OMA.S_mo_410542

open MeasureTheory Filter
open scoped FourierTransform SchwartzMap Pointwise Topology ContDiff

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Natural index k corresponds to the source index j = k − 1. -/
theorem main : ∀ (n : ℕ) (c : Space n) (r α C : ℝ), 0 < r → 0 < α →
    ∀ u : ℕ → Lp ℂ ⊤ (volume : Measure (Space n)),
    (∀ k, ∃ f : Space n → ℂ, ContDiff ℝ ∞ f ∧ f =ᵐ[volume] (u k)) →
    (∀ k, Distribution.dsupport (𝓕 (Lp.toTemperedDistribution (u k)) ·) ⊆
      (2 ^ ((k : ℝ) - 1) : ℝ) • Metric.ball c r) →
    (∀ k, ‖u k‖ ≤ C * (2 : ℝ) ^ (-(k - 1 : ℝ) * α)) →
    ∃ T : 𝓢'(Space n, ℂ), Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, Lp.toTemperedDistribution (u k)) atTop (𝓝 T) := by sorry

end OMA.S_mo_410542
