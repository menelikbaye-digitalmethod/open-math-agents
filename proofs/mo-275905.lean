import OMAStatements.S_mo_275905

open scoped Matrix.Norms.Frobenius

private lemma entry_le_frobenius {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) : ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  calc
    ‖M i j‖ = Real.sqrt (‖M i j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt <|
      (Finset.single_le_sum (fun k _ => sq_nonneg ‖M i k‖) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun l _ =>
          Finset.sum_nonneg fun k _ => sq_nonneg ‖M l k‖) (Finset.mem_univ i))

private lemma frobenius_eq_trace {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖M‖ = Real.sqrt ((M.conjTranspose * M).trace.re) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  simp only [Real.rpow_two, Complex.sq_norm, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Complex.re_sum, Matrix.conjTranspose_apply, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  exact Finset.sum_comm

theorem OMA.solution : type_of% @OMA.S_mo_275905.main := by
  intro n A B D _ _ _ i
  let U := D * A
  change ‖(U ^ 3 * B) i i‖ ≤
    (Real.sqrt ((U.conjTranspose * U).trace.re)) ^ 3 *
      Real.sqrt ((B.conjTranspose * B).trace.re)
  calc
    ‖(U ^ 3 * B) i i‖ ≤ ‖U ^ 3 * B‖ := entry_le_frobenius _ _ _
    _ ≤ ‖U ^ 3‖ * ‖B‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ ‖U‖ ^ 3 * ‖B‖ :=
      mul_le_mul_of_nonneg_right (norm_pow_le' U (by decide)) (norm_nonneg B)
    _ = _ := by rw [frobenius_eq_trace U, frobenius_eq_trace B]
