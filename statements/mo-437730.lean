import Mathlib

namespace OMA.S_mo_437730

/-- https://mathoverflow.net/questions/437730
For an increasing sequence of exponent sets, the union of their Newton
polytopes (convex hulls) equals the convex hull of the union. This supplies
an algebraic limiting Newton polytope, without asserting closedness or
boundedness of the limit. The statement applies in every finite dimension. -/
theorem main : ∀ (d : ℕ) (A : ℕ → Set (Fin d → ℝ)) (hA : Monotone A),
    (⋃ n, convexHull ℝ (A n)) = convexHull ℝ (⋃ n, A n) := by
  sorry

end OMA.S_mo_437730
