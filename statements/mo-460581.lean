import Mathlib
open scoped Matrix

namespace OMA.S_mo_460581

/-- A special case of the operator polynomial in MathOverflow 460581,
`X³ - X = 0`, has a continuum of positive semidefinite self-adjoint
matrix solutions: each orthogonal projection onto a real unit vector is a
solution. This finite-dimensional example does not solve the general equation.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (a b : ℝ) (h : a^2 + b^2 = 1),
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![a^2, a*b; a*b, b^2]
    P.transpose = P ∧ P * P * P - P = 0 ∧
    ∀ v : Fin 2 → ℝ, 0 ≤ ∑ i, ∑ j, v i * P i j * v j := by
  sorry

end OMA.S_mo_460581
