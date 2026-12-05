import Mathlib

/-!
# A primitive binary matrix with a zero second eigenvalue
The question asks about the non-leading spectrum of primitive 0–1 matrices.
For the 2 by 2 all-ones matrix, all entries are positive and its
characteristic polynomial is X(X-2); thus the non-leading eigenvalue is 0.

Source: https://mathoverflow.net/questions/462876
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_462876

def A : Matrix (Fin 2) (Fin 2) ℚ := !![1,1;1,1]

theorem main : (∀ i j, 0 < A i j) ∧
    A.charpoly = Polynomial.X * (Polynomial.X - Polynomial.C 2) := by sorry

end OMA.S_mo_462876