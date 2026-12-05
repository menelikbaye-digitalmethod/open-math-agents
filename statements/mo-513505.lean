import Mathlib

/-! Source: https://mathoverflow.net/questions/513505 -/

open Metric Set

namespace OMA.S_mo_513505

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A sufficient condition for the outer envelope of moving circles to bound
a convex region. The surplus radius at an interpolated parameter must
dominate the deviation of the center from the corresponding chord. -/
theorem main : ∀ (a b : ℝ) (C : ℝ → Plane) (r : ℝ → ℝ),
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 →
      ‖u • C s + v • C t - C (u * s + v * t)‖ ≤
        r (u * s + v * t) - (u * r s + v * r t)) →
    Convex ℝ {x : Plane | ∃ t ∈ Icc a b, x ∈ closedBall (C t) (r t)} := by sorry

end OMA.S_mo_513505
