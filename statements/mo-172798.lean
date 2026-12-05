import Mathlib

/-!
# A rank-one determinant in dimension two
The question contains determinants of the form det(A+k vvᵀ). For a general
real 2 by 2 matrix A and v = (x,y), this computes that determinant explicitly.
The identity also holds without the question's positive-semidefinite condition.

Source: https://mathoverflow.net/questions/172798
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_172798

theorem main : ∀ a b c d k x y : ℝ,
    Matrix.det ((!![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℝ) +
      k • (!![x*x,x*y;y*x,y*y] : Matrix (Fin 2) (Fin 2) ℝ)) =
      a*d-b*c+k*(d*x^2-(b+c)*x*y+a*y^2) := by sorry

end OMA.S_mo_172798