import Mathlib

namespace OMA.S_mo_382553

/-- Source: https://mathoverflow.net/questions/382553
For the open disk of positive radius in the complex plane, its center has
two distinct nearest points on the boundary circle, hence is in the cut
locus defined in the question. We formalize the circle and nearest-point
property; identification of the circle with the disk boundary is standard
and not formalized, and no claim is made about other points or perturbations. -/
theorem main : ∀ r : ℝ, 0 < r →
    (0 : ℂ) ∈ Metric.ball 0 r ∧
    ∃ z w : ℂ, z ≠ w ∧ z ∈ Metric.sphere 0 r ∧ w ∈ Metric.sphere 0 r ∧
      (∀ u ∈ Metric.sphere (0 : ℂ) r, dist (0 : ℂ) z ≤ dist 0 u) ∧
      (∀ u ∈ Metric.sphere (0 : ℂ) r, dist (0 : ℂ) w ≤ dist 0 u) := by
  sorry

end OMA.S_mo_382553