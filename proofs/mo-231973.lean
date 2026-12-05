import OMAStatements.S_mo_231973
import Mathlib
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_231973.main := by
  intro k l Q B hQ hd
  have h : Qᵀ * fromCols B (Q.submatrix id Sum.inr) =
      fromBlocks ((Qᵀ.submatrix Sum.inl id) * B) 0 ((Qᵀ.submatrix Sum.inr id) * B) 1 := by
    rw [mul_fromCols]
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j =>
        change (Qᵀ * Q) (.inl i) (.inr j) = 0
        simp [hQ, one_apply]
    | inr i =>
      cases j with
      | inl j => rfl
      | inr j =>
        change (Qᵀ * Q) (.inr i) (.inr j) = (1 : Matrix (Fin l) (Fin l) ℝ) i j
        simp [hQ, one_apply]
  simpa only [det_mul, det_transpose, hd, det_fromBlocks_zero₁₂, det_one, mul_one, one_mul] using (congrArg Matrix.det h).symm