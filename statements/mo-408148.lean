import Mathlib

/-!
# The direct sum monoid of matrices of all shapes

Source: https://mathoverflow.net/questions/408148
Credit: @zarnab222-dev

For a commutative *-ring (R,*), the source considers the monoid M(R,*) of matrices over R of all
possible shapes (including those with 0 rows or 0 columns) under the direct sum, and states in its
Note 1 that M(R,*) is not commutative unless R = 0 (the zero ring). This states that assertion in the
form: the direct sum is commutative on all matrices of all shapes if and only if R is the zero ring
(R has at most one element). The direct sum of an m x n and a p x q matrix is the block diagonal
(m+p) x (n+q) matrix, with Fin (m+p) identified with Fin m followed by Fin p.
-/

namespace OMA.S_mo_408148

/-- A matrix over R of arbitrary shape rows x cols (either may be 0). -/
structure Mat (R : Type) where
  rows : ℕ
  cols : ℕ
  entries : Matrix (Fin rows) (Fin cols) R

/-- The direct sum (block diagonal matrix) of A and B. -/
def dsum {R : Type} [Zero R] (A B : Mat R) : Mat R :=
  ⟨A.rows + B.rows, A.cols + B.cols,
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A.entries 0 0 B.entries)⟩

theorem main : ∀ (R : Type) [CommRing R] [StarRing R],
    (∀ A B : Mat R, dsum A B = dsum B A) ↔ Subsingleton R := by
  sorry

end OMA.S_mo_408148
