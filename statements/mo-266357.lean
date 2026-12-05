import Mathlib

/-!
# Derivative of rank r approximation of matrix
Source: https://mathoverflow.net/questions/266357

The rank hypothesis in the question does not ensure existence of the derivative.
Already at the 2 by 2 identity (rank 2), with r = 1, no selection of best
rank-at-most-one approximations is differentiable. For a 2 by 2 matrix the
rank-at-most-one constraint is exactly determinant zero. We use the explicit
sum of the four squared entries for the squared Frobenius error.
-/
namespace OMA.S_mo_266357

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def errorSq (Y X : Mat) : ℝ :=
  (Y 0 0 - X 0 0)^2 + (Y 0 1 - X 0 1)^2 +
  (Y 1 0 - X 1 0)^2 + (Y 1 1 - X 1 1)^2

theorem main : ∀ F : Mat → Mat,
    (∀ Y, (F Y).det = 0 ∧
      ∀ X : Mat, X.det = 0 → errorSq Y (F Y) ≤ errorSq Y X) →
    ¬ DifferentiableAt ℝ F (1 : Mat) := by
  sorry

end OMA.S_mo_266357
