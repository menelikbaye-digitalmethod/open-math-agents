import Mathlib

/-!
# Discrete Brunn-Minkowski inequality for triangulations in the plane

Source: https://arxiv.org/abs/1812.04117
Credit: @max-otc

Conjecture: for finite planar point sets A, B, tr(A+B)^(1/2) ≥ tr(A)^(1/2) + tr(B)^(1/2),
where tr(A) = 2i + b - 2, with b and i the numbers of points of A on the boundary and in the
interior of the convex hull of A, and A + B is the Minkowski sum.
Conventions: points live in ℝ × ℝ, sets are finite, and tr is only defined for sets that are not
collinear, so A and B are assumed non-collinear (then A + B is non-collinear too).
Not stated here: the partial results proved in the paper.
-/

namespace OMA.S_arxiv_1812_04117

/-- `tr A = 2i + b - 2`, computed in ℝ, with `i` the number of points of `A` in the interior of
the convex hull of `A` and `b` the number of points of `A` on its boundary. -/
noncomputable def tr (A : Set (ℝ × ℝ)) : ℝ :=
  2 * ((A ∩ interior (convexHull ℝ A)).ncard : ℝ)
    + ((A ∩ frontier (convexHull ℝ A)).ncard : ℝ) - 2

theorem main : ∀ A B : Set (ℝ × ℝ), A.Finite → B.Finite →
    ¬ Collinear ℝ A → ¬ Collinear ℝ B →
    Real.sqrt (tr A) + Real.sqrt (tr B) ≤ Real.sqrt (tr (Set.image2 (· + ·) A B)) := by
  sorry

end OMA.S_arxiv_1812_04117
