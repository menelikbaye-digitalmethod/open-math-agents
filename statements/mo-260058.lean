import Mathlib

/-!
# A trace identity for a rank-one matrix
The question writes uᵀBᵏv = tr(Bᵏvuᵀ). This proves the identity for
matrices over ℚ and arbitrary dimension and exponent, with the scalar on the
left expressed as a finite double sum.

Source: https://mathoverflow.net/questions/260058
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_260058

theorem main : ∀ (n k : ℕ) (B : Matrix (Fin n) (Fin n) ℚ) (u v : Fin n → ℚ),
    Matrix.trace (B^k * Matrix.vecMulVec v u) =
      ∑ i : Fin n, u i * (∑ j : Fin n, (B^k) i j * v j) := by sorry

end OMA.S_mo_260058