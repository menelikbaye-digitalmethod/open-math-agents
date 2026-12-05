import Mathlib

/-!
# One-row matrices are totally unimodular

For the one-row case of the signing problem, any matrix with entries 0, 1,
or -1 is already totally unimodular. In particular, a binary one-row input
requires no sign changes. The general algorithmic question is not addressed.

Source: https://mathoverflow.net/questions/301313
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_301313

theorem main : ∀ (n : ℕ) (A : Matrix (Fin 1) (Fin n) ℤ),
  (∀ j, A 0 j = 0 ∨ A 0 j = 1 ∨ A 0 j = -1) → A.IsTotallyUnimodular := by sorry

end OMA.S_mo_301313