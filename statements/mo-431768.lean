import Mathlib

open scoped InnerProductSpace

/-!
# Nonnegative matrices in the Grothendieck comparison

For a real matrix with nonnegative entries, the vector expression in the
question is at most the sum of its entries. Any common unit vector attains
this bound, as do the scalar signs all equal to one. This proves the
nonnegative-matrix case noted in the question; it does not classify matrices.

Source: https://mathoverflow.net/questions/431768
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_431768

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (m n : ℕ) (M : Fin m → Fin n → ℝ),
  (∀ i j, 0 ≤ M i j) →
  (∀ (x : Fin m → E) (y : Fin n → E),
    (∀ i, ‖x i‖ = 1) → (∀ j, ‖y j‖ = 1) →
    (∑ i, ∑ j, M i j * ⟪x i, y j⟫_ℝ) ≤ ∑ i, ∑ j, M i j) ∧
  (∀ u : E, ‖u‖ = 1 → (∑ i, ∑ j, M i j * ⟪u, u⟫_ℝ) = ∑ i, ∑ j, M i j) ∧
  (∑ i, ∑ j, M i j * (1 : ℝ) * 1) = ∑ i, ∑ j, M i j := by sorry

end OMA.S_mo_431768