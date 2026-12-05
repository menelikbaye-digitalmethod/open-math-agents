import Mathlib

/-! # Rank-one update of a stored inverse
For a stored invertible matrix A and an n × 1 column U, the Woodbury identity
updates the inverse after adding U Uᵀ using only a 1 × 1 inverse, provided
that inverse exists. This applies to rank-one updates of an already stored
subset sum; it does not assert a method for arbitrary unstored subset sums.
Source: https://mathoverflow.net/questions/140820
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_140820

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin 1) ℝ),
    IsUnit A → IsUnit (1 + U.transpose * A⁻¹ * U) →
    (A + U * U.transpose)⁻¹ =
      A⁻¹ - A⁻¹ * U * (1 + U.transpose * A⁻¹ * U)⁻¹ * U.transpose * A⁻¹ := by sorry

end OMA.S_mo_140820