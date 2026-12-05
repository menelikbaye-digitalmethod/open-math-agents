import Mathlib

/-! # Low-rank weight updates via the Woodbury identity
If the diagonal weight matrix is factored as U V with k columns in U, an
invertible A permits its inverse to be reused: solving with A + U V B then
requires inverting only the k × k matrix 1 + V B A⁻¹ U, when that matrix is
invertible. This covers sparse weight updates and makes no runtime claim.
Source: https://mathoverflow.net/questions/310173
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_310173

theorem main : ∀ (n k : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin k) ℝ) (V : Matrix (Fin k) (Fin n) ℝ),
    IsUnit A → IsUnit (1 + V * B * A⁻¹ * U) →
    (A + U * V * B)⁻¹ = A⁻¹ - A⁻¹ * U * (1 + V * B * A⁻¹ * U)⁻¹ * V * B * A⁻¹ := by sorry

end OMA.S_mo_310173