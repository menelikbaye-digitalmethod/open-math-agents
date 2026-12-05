import OMAStatements.S_mo_304416

open Matrix OMA.S_mo_304416

noncomputable def rotationX (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t]

noncomputable def rotationY (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos t, 0, Real.sin t; 0, 1, 0; -Real.sin t, 0, Real.cos t]

theorem rotationX_mem (t : ℝ) :
    rotationX t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotationX, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]
  · simp [rotationX, Matrix.det_fin_three]
    nlinarith [Real.sin_sq_add_cos_sq t]

theorem rotationY_mem (t : ℝ) :
    rotationY t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotationY, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]
  · simp [rotationY, Matrix.det_fin_three]
    nlinarith [Real.sin_sq_add_cos_sq t]

theorem vecEntryTwo {R : Type*} (a b c : R) : ![a, b, c] (2 : Fin 3) = c := rfl

theorem OMA.solution : type_of% @OMA.S_mo_304416.main := by
  constructor
  · intro x axis v hx hv
    rw [area, rotationField, cross_cross_eq_smul_sub_smul,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, hx, hv]
    simp
  · refine ⟨![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ?_, ?_, ?_, ?_⟩
    · norm_num [Fin.sum_univ_three, dotProduct, vecEntryTwo]
    · refine ⟨rotationX, rotationX_mem, ?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [rotationX]
      · apply hasDerivAt_pi.mpr
        intro i
        fin_cases i
        · simpa [rotationX, rotationField, cross_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_three] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
        · convert (Real.hasDerivAt_sin 0).neg using 1 <;>
            simp [rotationX, rotationField, cross_apply, Matrix.mulVec, dotProduct,
              Fin.sum_univ_three] <;> rfl
        · simpa [rotationX, rotationField, cross_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_three] using (Real.hasDerivAt_cos 0)
    · refine ⟨rotationY, rotationY_mem, ?_, ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [rotationY]
      · apply hasDerivAt_pi.mpr
        intro i
        fin_cases i
        · simpa [rotationY, rotationField, cross_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_three] using (Real.hasDerivAt_sin 0)
        · simpa [rotationY, rotationField, cross_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_three] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
        · simpa [rotationY, rotationField, cross_apply, Matrix.mulVec, dotProduct,
            Fin.sum_univ_three] using (Real.hasDerivAt_cos 0)
    · norm_num [area, rotationField, cross_apply, dotProduct, Fin.sum_univ_three, vecEntryTwo]
