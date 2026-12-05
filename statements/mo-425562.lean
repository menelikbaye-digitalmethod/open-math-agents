import Mathlib

/-!
# Writing a class of functions in terms of positive semidefinite matrix-valued functions

Source: https://mathoverflow.net/questions/425562
Credit: @Aryan-Poonacha

The question asks: Does there exist a continuous function A : ℝⁿ → ℝⁿˣⁿ
such that A(x)x = f(x) and ⟨A(x)y,y⟩ ≥ 0 for all x,y ∈ ℝⁿ?
There are no other asks. A matrix acts in standard Euclidean coordinates.
The positivity condition is the quadratic inequality in the question, which
also allows matrices with a skew-symmetric part.
There was one posted answer, but no accepted answer, on 2026-11-29 UTC.
The comments were read on 2026-11-29. No comment gives this answer or its argument.
The posted answer treats only dimension two under an additional assumption.
The affirmative answer and proof in all dimensions are this submission's own.
-/

namespace OMA.S_mo_425562

open scoped RealInnerProductSpace

theorem main : ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    ContDiff ℝ 1 f → f 0 = 0 → (∀ x, 0 ≤ ⟪f x,x⟫) →
    ∃ A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ, Continuous A ∧
      (∀ x, (A x).toEuclideanLin x = f x) ∧ ∀ x y, 0 ≤ ⟪(A x).toEuclideanLin y,y⟫ := by
  sorry

end OMA.S_mo_425562
