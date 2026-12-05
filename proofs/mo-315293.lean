import OMAStatements.S_mo_315293

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315293.main) := by
  intro h
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  have hns : ¬ J.IsSymm := by
    intro hs
    have := hs.apply 0 1
    norm_num [J] at this
  have hspl : J.charpoly.Splits := by
    rw [Matrix.charpoly_fin_two]
    simpa [J, Matrix.trace_fin_two, Matrix.det_fin_two] using
      (Polynomial.Splits.X_pow (R := ℝ) 2)
  obtain ⟨P, hs⟩ := h 2 J hns hspl
  let S := (P.val : Matrix (Fin 2) (Fin 2) ℝ) * J * (P⁻¹).val
  have hJ : J * J = 0 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [J, Matrix.mul_apply, Fin.sum_univ_two]
  have hS : S * S = 0 := by
    change (P.val * J * (P⁻¹).val) * (P.val * J * (P⁻¹).val) = 0
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc J J, hJ, zero_mul, mul_zero]
  have he : S.conjTranspose = S := by
    ext i j
    change star (S j i) = S i j
    rw [star_trivial]
    exact hs.apply i j
  have hz : S = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp (by rw [he]; exact hS)
  have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => ((P⁻¹).val : Matrix _ _ ℝ) * M * P.val) hz
  have : J = 0 := by simpa [S, mul_assoc] using hh
  have := congrFun (congrFun this 0) 1
  norm_num [J] at this
