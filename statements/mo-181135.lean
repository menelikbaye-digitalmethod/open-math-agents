import Mathlib

/-!
# Generalized Sylvester equations with diagonal coefficients

When every A_j and B_j is diagonal, the generalized Sylvester equation in
the question decouples entrywise. If each coefficient sum Σ_j a_j(i)b_j(l)
is nonzero, its unique solution has X_il=F_il/Σ_j a_j(i)b_j(l).
This covers any number of terms, but does not address the general dense
matrix complexity question.

Source: https://mathoverflow.net/questions/181135
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_181135

noncomputable def op {n k : ℕ} (a b : Fin k → Fin n → ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ j, Matrix.diagonal (a j) * X * (Matrix.diagonal (b j)).transpose

theorem main : ∀ (n k : ℕ) (a b : Fin k → Fin n → ℂ)
    (F : Matrix (Fin n) (Fin n) ℂ),
    (∀ i l, (∑ j, a j i * b j l) ≠ 0) →
    (∃! X, op a b X = F) ∧
    (∀ X, op a b X = F → ∀ i l, X i l = F i l / (∑ j, a j i * b j l)) := by sorry

end OMA.S_mo_181135