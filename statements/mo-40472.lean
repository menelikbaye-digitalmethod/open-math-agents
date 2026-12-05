import Mathlib

/-!
# A word orthogonal to a matrix commutator
The question considers words t for which the trace of [A,B]t(A,B) vanishes.
The word t = x has this property for matrices over any commutative ring.

Source: https://mathoverflow.net/questions/40472
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_40472

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℤ),
    Matrix.trace ((A*B-B*A)*A) = 0 := by sorry

end OMA.S_mo_40472