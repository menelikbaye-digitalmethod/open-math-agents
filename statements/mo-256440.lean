import Mathlib

/-!
# Telescoping the matrix geometric sum

The matrix sum in the orbit problem satisfies the two standard telescoping
identities when multiplied by A-I on either side. This holds for all integer
square matrices, including the invertible matrices in the question. It does
not decide the subgroup-membership problem.

Source: https://mathoverflow.net/questions/256440
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_256440

theorem main : ∀ (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
  (∑ i ∈ Finset.range (k+1), A^i) * (A-1) = A^(k+1)-1 ∧
  (A-1) * (∑ i ∈ Finset.range (k+1), A^i) = A^(k+1)-1 := by sorry

end OMA.S_mo_256440