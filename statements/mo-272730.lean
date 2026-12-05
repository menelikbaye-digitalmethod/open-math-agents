import Mathlib

namespace OMA.S_mo_272730

/-- A rank-one-valued cusp in four real dimensions. -/
def cusp (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![|x 0|, 0, 0, 0]

/-- https://mathoverflow.net/questions/272730
The map (x₀,x₁,x₂,x₃)↦(|x₀|,0,0,0) is continuous but not differentiable
at zero; away from x₀=0 it is differentiable with zero Jacobian determinant.
This verifies a degenerate candidate for the regularity question; it does not
formalize Sobolev membership or the weak PDE.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : Continuous cusp ∧ ¬ DifferentiableAt ℝ cusp 0 ∧
    ∀ x, x 0 ≠ 0 → DifferentiableAt ℝ cusp x ∧
      (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))
        (fderiv ℝ cusp x).toLinearMap).det = 0 := by
  sorry

end OMA.S_mo_272730