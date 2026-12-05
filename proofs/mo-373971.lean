import OMAStatements.S_mo_373971

open OMA.S_mo_373971

private def rowM (a : ℝ) : Matrix (Fin 1) (Fin 2) ℝ := fun _ => ![a,0]

private def scalarM (a : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => a

private theorem gram (a : ℝ) : rowM a * (rowM a).transpose =
    scalarM (a^2) := by
  ext i j
  simp [scalarM, rowM, Matrix.mul_apply, Fin.sum_univ_two, pow_two]

private theorem pinv_row (a : ℝ) (ha : a ≠ 0) :
    pinv (rowM a) = (rowM a⁻¹).transpose := by
  have hi : (rowM a * (rowM a).transpose)⁻¹ = scalarM ((a^2)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [gram]
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, scalarM, ha]
  unfold pinv
  rw [hi]
  ext i j
  fin_cases i <;> simp [scalarM, rowM, Matrix.mul_apply, Matrix.transpose_apply, pow_two, ha, mul_assoc]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373971.main) := by
  intro h
  obtain ⟨C, hb⟩ := h 1 2 (by decide) 1 zero_lt_one
  let t := max C 0 + 2
  have ht : 1 < t := by dsimp [t]; linarith [le_max_right C 0]
  have htC : C < t - 1 := by dsimp [t]; linarith [le_max_left C 0]
  have hpos : 0 < t := by linarith
  have hi : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht.le
  have hd (a : ℝ) (ha : a ≠ 0) : (rowM a * (rowM a).transpose).det ≠ 0 := by
    rw [gram, Matrix.det_fin_one]
    exact pow_ne_zero _ ha
  have close : frob (rowM 1 - rowM t⁻¹) ≤ 1 := by
    simp [frob, rowM, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_nonneg (sub_nonneg.mpr hi)]
    <;> positivity
  have bad := hb (rowM 1) (rowM t⁻¹) (hd 1 one_ne_zero) (hd _ (inv_ne_zero hpos.ne')) close
  rw [pinv_row 1 one_ne_zero, pinv_row _ (inv_ne_zero hpos.ne')] at bad
  simp [frob, rowM, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht.le)] at bad
  linarith
