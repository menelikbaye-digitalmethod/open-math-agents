import Mathlib

/-!
# Solving Boolean-semiring linear systems
The question asks for nontrivial semirings whose linear equations can be
solved efficiently. For the Boolean semiring (OR as addition and AND as
multiplication), a system is solvable exactly when every true right-hand
side row contains a coefficient in a column absent from all false rows.
This criterion can be checked by finite scans of the matrix.

Source: https://mathoverflow.net/questions/121390
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_121390

theorem main : ∀ (m n : ℕ) (C : Fin m → Fin n → Bool) (b : Fin m → Bool),
    (∃ x : Fin n → Bool, ∀ i, (∃ j, C i j = true ∧ x j = true) ↔ b i = true) ↔
    (∀ i, b i = true → ∃ j, C i j = true ∧ ∀ k, b k = false → C k j = false) := by sorry

end OMA.S_mo_121390