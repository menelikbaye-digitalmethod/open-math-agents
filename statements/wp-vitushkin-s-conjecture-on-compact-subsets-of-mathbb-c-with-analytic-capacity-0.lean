import Mathlib

namespace OMA.S_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

/-- All normalized bounded holomorphic functions off the compact set have zero
coefficient of the reciprocal variable at infinity. -/
def ZeroAnalyticCapacity (K : Set ℂ) : Prop :=
  ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f Kᶜ →
    (∀ z ∉ K, ‖f z‖ ≤ 1) →
    Tendsto f (cocompact ℂ) (𝓝 0) →
    Tendsto (fun z => z * f z) (cocompact ℂ) (𝓝 0)

/-- Signed coordinate of the orthogonal projection onto the direction at angle θ. -/
def projection (θ : ℝ) (z : ℂ) : ℝ :=
  z.re * Real.cos θ + z.im * Real.sin θ

/-- Integral of the lengths of all orthogonal projections over unoriented directions. -/
def favardLength (K : Set ℂ) : ℝ≥0∞ :=
  ∫⁻ θ in Ico 0 Real.pi, volume (projection θ '' K)

/-- The remaining direction of Vitushkin's conjecture. -/
theorem main : ∀ K : Set ℂ, IsCompact K →
    ZeroAnalyticCapacity K → favardLength K = 0 := by
  sorry

end

end OMA.S_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0
