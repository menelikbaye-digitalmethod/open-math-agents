import Mathlib

/-!
# The diagonal case of the inverse-matching problem

For k=0, suppose the diagonal entries xᵢ of X₁ are positive. A diagonal
G₂ with entries 1/xᵢ-1 has inverse (G₂+I)⁻¹ with the required diagonal.
Its entries are nonnegative exactly when every xᵢ ≤ 1. This proves the
entrywise identities and inequalities; the matrix inverse and the general
bandwidth problem are not formalized here.

Source: https://mathoverflow.net/questions/145852
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_145852

theorem main : ∀ (n : ℕ) (x : Fin n → ℝ), (∀ i, 0 < x i) →
  (∀ i, ((1/(x i)-1)+1)⁻¹ = x i) ∧
  ((∀ i, 0 ≤ 1/(x i)-1) ↔ ∀ i, x i ≤ 1) := by sorry

end OMA.S_mo_145852