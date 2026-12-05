import Mathlib

/-!
The question asks about numerical care when using the Woodbury identity in the special case
(A + U B Uᵀ)⁻¹ = A⁻¹ - A⁻¹ U (B⁻¹ + Uᵀ A⁻¹ U)⁻¹ Uᵀ A⁻¹. This file states that identity for
real matrices, with A, B and B⁻¹ + Uᵀ A⁻¹ U invertible.

Source: https://mathoverflow.net/questions/80340
-/

namespace OMA.S_mo_80340

/-- The Woodbury identity (A + U B Uᵀ)⁻¹ = A⁻¹ - A⁻¹ U (B⁻¹ + Uᵀ A⁻¹ U)⁻¹ Uᵀ A⁻¹. -/
theorem main : ∀ (k m : ℕ) (A : Matrix (Fin k) (Fin k) ℝ) (U : Matrix (Fin k) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ), IsUnit A → IsUnit B → IsUnit (B⁻¹ + U.transpose * A⁻¹ * U) →
    (A + U * B * U.transpose)⁻¹ =
      A⁻¹ - A⁻¹ * U * (B⁻¹ + U.transpose * A⁻¹ * U)⁻¹ * U.transpose * A⁻¹ := by
  sorry

end OMA.S_mo_80340
