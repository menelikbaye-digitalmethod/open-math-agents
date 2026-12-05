import Mathlib

/-!
# A determinant obstruction for a matrix commutator

In the equation ABA⁻¹B⁻¹=E from the question, if E is diagonal then the
product of its diagonal entries must equal 1. Thus the solution space is
empty when that product is different from 1. This necessary condition does
not classify the solution space or its topology.

Source: https://mathoverflow.net/questions/134452
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_134452

theorem main : ∀ (n : ℕ) (A B : (Matrix (Fin n) (Fin n) ℂ)ˣ) (e : Fin n → ℂ),
  ((↑(A*B*A⁻¹*B⁻¹)) : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal e →
  ∏ i, e i = 1 := by sorry

end OMA.S_mo_134452