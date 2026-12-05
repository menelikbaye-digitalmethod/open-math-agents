import OMAStatements.S_mo_243756

open OMA.S_mo_243756

theorem OMA.solution : type_of% @OMA.S_mo_243756.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  · intro x y hxy
    constructor
    · simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases hxy with hx | hy
      · have : 0 < x ^ 2 := sq_pos_of_ne_zero hx
        nlinarith [sq_nonneg y]
      · have : 0 < y ^ 2 := sq_pos_of_ne_zero hy
        nlinarith [sq_nonneg x]
    · simp only [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases hxy with hx | hy
      · have : 0 < x ^ 2 := sq_pos_of_ne_zero hx
        nlinarith [sq_nonneg (x - (9 / 10 : ℝ) * y), sq_nonneg y]
      · have : 0 < y ^ 2 := sq_pos_of_ne_zero hy
        nlinarith [sq_nonneg (x - (9 / 10 : ℝ) * y)]
  · simp only [A, B, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
