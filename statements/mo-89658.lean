import Mathlib

/-!
# Weight-one codewords and isolated variable vertices

For a binary parity-check matrix A, the vector supported at a single
coordinate j belongs to its kernel exactly when column j is zero. In the
question's Tanner graph, this says that a weight-one codeword occurs at j
exactly when the corresponding variable vertex has no neighbors.

Source: https://mathoverflow.net/questions/89658
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_89658

theorem main : ∀ m n : ℕ, ∀ (A : Matrix (Fin m) (Fin n) (ZMod 2)) (j : Fin n),
    A.mulVec (Pi.single j 1) = 0 ↔ ∀ i, A i j = 0 := by sorry

end OMA.S_mo_89658