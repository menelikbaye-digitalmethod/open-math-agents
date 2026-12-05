import Mathlib

/-!
# Simultaneous similarity preserves commutation
The question asks for approximate simultaneous diagonalization of two
noncommuting matrices. A necessary condition for exact simultaneous
similarity to commuting matrices is that the original matrices commute.
The statement proves the equivalence for any mutually inverse V and W.

Source: https://mathoverflow.net/questions/315215
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_315215

theorem main : ∀ (n : ℕ) (A B V W : Matrix (Fin n) (Fin n) ℂ),
    V*W=1 → W*V=1 →
    ((V*A*W)*(V*B*W)=(V*B*W)*(V*A*W) ↔ A*B=B*A) := by sorry

end OMA.S_mo_315215