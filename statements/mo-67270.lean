import Mathlib

/-!
# Singular blocks need not make a singular block matrix

This gives an explicit n = 2 example for the first block matrix in the
question: all sixteen 2-by-2 blocks are singular and the four diagonal blocks
are zero, yet the 8-by-8 matrix has a right inverse. The question's more
specific transposed-block variant is not addressed.

Source: https://mathoverflow.net/questions/67270
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_67270

theorem main : ∃ A B : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℚ,
  (∀ i : Fin 4, ∀ r s : Fin 2, A (i,r) (i,s) = 0) ∧
  (∀ i j : Fin 4, Matrix.det (fun r s : Fin 2 => A (i,r) (j,s)) = 0) ∧
  A * B = 1 := by sorry

end OMA.S_mo_67270