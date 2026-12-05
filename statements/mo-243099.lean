import Mathlib

/-! Source: https://mathoverflow.net/questions/243099 -/

open Matrix

namespace OMA.S_mo_243099

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- For the equation (X^{-1}=DXA), the linearized Newton equation at an
invertible (X) is (-X^{-1}HX^{-1}-DHA=DXA-X^{-1}).
A solvable instance with diagonal (D) and symmetric (A) can fail to
admit a Newton correction at the identity starting matrix. -/
theorem main : ∃ (D A X : Mat),
    (∀ i j, i ≠ j → D i j = 0) ∧ A.IsSymm ∧ IsUnit X.det ∧ X⁻¹ = D * X * A ∧
    ¬ ∃ H : Mat, -((1 : Mat)⁻¹ * H * (1 : Mat)⁻¹) - D * H * A =
      D * (1 : Mat) * A - (1 : Mat)⁻¹ := by sorry

end OMA.S_mo_243099
