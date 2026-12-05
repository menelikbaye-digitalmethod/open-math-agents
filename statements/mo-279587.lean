import Mathlib

namespace OMA.S_mo_279587

/-- The essential norm of `T`: its distance to the compact operators. -/
noncomputable def essNorm {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) : ℝ :=
  ⨅ K : {K : X →L[ℂ] X // IsCompactOperator K}, ‖T - K.1‖

/-- MathOverflow 279587, "essential norm versus invertibility"
https://mathoverflow.net/questions/279587

Let `X` be an infinite-dimensional Banach space and `T : X → X` a bounded operator. If `T` is
invertible and `‖T‖ₑ = ‖T‖` (`‖·‖ₑ` the essential norm, the distance to the compact operators), is
it true that `‖T⁻¹‖ = ‖T⁻¹‖ₑ`? We state this implication (complex scalars). -/
theorem main : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X],
    ¬ FiniteDimensional ℂ X → ∀ T : X ≃L[ℂ] X,
    essNorm (T : X →L[ℂ] X) = ‖(T : X →L[ℂ] X)‖ →
    essNorm (T.symm : X →L[ℂ] X) = ‖(T.symm : X →L[ℂ] X)‖ := by
  sorry

end OMA.S_mo_279587
