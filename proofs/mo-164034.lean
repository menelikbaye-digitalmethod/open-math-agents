import OMAStatements.S_mo_164034

open OMA.S_mo_164034

theorem OMA.solution : type_of% @OMA.S_mo_164034.main := by
  intro n p _ A B hA hB b x y hxy
  subst B
  let s (v : Fin n → ℝ) (i : Fin p) := Real.sigmoid (A.mulVec v i + b i)
  change A.transpose.mulVec (s x) = A.transpose.mulVec (s y) at hxy
  have hz : A.transpose.mulVec (s x - s y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hsum := Matrix.dotProduct_transpose_mulVec A (x - y) (s x - s y)
  rw [hz, dotProduct_zero, Matrix.mulVec_sub] at hsum
  let z (i : Fin p) := (s x i - s y i) * (A.mulVec x i - A.mulVec y i)
  have hs : ∑ i, z i = 0 := hsum.symm
  have hnonneg (i : Fin p) : 0 ≤ z i := by
    rcases le_total (A.mulVec x i) (A.mulVec y i) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.sigmoid_monotone (add_le_add h le_rfl))) (sub_nonpos.mpr h)
    · exact mul_nonneg
        (sub_nonneg.mpr (Real.sigmoid_monotone (add_le_add h le_rfl))) (sub_nonneg.mpr h)
  apply hA
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp hs i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi with h | h
  · exact add_right_cancel (Real.sigmoid_injective (sub_eq_zero.mp h))
  · exact sub_eq_zero.mp h
