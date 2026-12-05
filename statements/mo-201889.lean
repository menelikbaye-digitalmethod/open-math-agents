import Mathlib

open MeasureTheory Set

namespace OMA.S_mo_201889

/-- Is there a universal positive normalizer that makes the moment integral
convex in its exponent for positive log-convex functions with finite moments?
Source: https://mathoverflow.net/questions/201889 -/
theorem main :
    ∃ G : ℝ → ℝ, (∀ t, 0 < G t) ∧
      ∀ f : ℝ → ℝ,
        (∀ u ∈ Ioi (0 : ℝ), 0 < f u) →
        ConvexOn ℝ (Ioi 0) (fun u => Real.log (f u)) →
        (∀ x ∈ Ioi (-1 : ℝ), IntegrableOn (fun u => u ^ x * f u) (Ioi 0)) →
        ConvexOn ℝ (Ioi (-1 : ℝ))
          (fun x => (∫ u in Ioi (0 : ℝ), u ^ x * f u) / G (x + 1)) := by
  sorry

end OMA.S_mo_201889
