import Mathlib

open Matrix

namespace OMA.S_mo_231973

/-- In a positively oriented orthonormal basis given by the columns of Q,
the determinant of the indicated k-by-k matrix of inner products equals
the determinant obtained by adjoining the remaining basis columns to B. -/
theorem main :
    ∀ (k l : ℕ) (Q : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℝ)
      (B : Matrix (Fin k ⊕ Fin l) (Fin k) ℝ),
      Q.transpose * Q = 1 → Q.det = 1 →
      ((Q.transpose.submatrix Sum.inl id) * B).det =
        (fromCols B (Q.submatrix id Sum.inr)).det := by
  sorry

end OMA.S_mo_231973
