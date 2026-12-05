import OMAStatements.S_mo_389386

open OMA.S_mo_389386

theorem OMA.solution : type_of% @OMA.S_mo_389386.main := by
  let x : Fin 2 → Fin 1 → ℝ := ![![1], ![2]]
  refine ⟨1, 2, x, by decide, by decide, ?_, ?_⟩
  · refine ⟨![1, 0], ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
    · have h : weighted x ![1, 0] = 1 := by
        ext i j
        fin_cases i
        fin_cases j
        simp [weighted, outer, x, Fin.sum_univ_two]
      rw [h]
      exact Matrix.PosDef.one
  · rintro ⟨a, -, -, ha, h⟩
    let A := weighted x a
    have h₀ : outer (x 0) = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [outer, x]
    have h₁ : outer (x 1) = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i
      fin_cases j
      norm_num [outer, x]
    have he := h 0 1 (by decide)
    change (A⁻¹ * outer (x 0)).trace = (A⁻¹ * outer (x 1)).trace at he
    rw [h₀, h₁, mul_one, Matrix.mul_smul, mul_one, Matrix.trace_smul, smul_eq_mul] at he
    have htrace : A⁻¹ 0 0 = 0 := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_one] at he
      linarith
    have hzero : A⁻¹ = 0 := by
      ext i j
      fin_cases i
      fin_cases j
      simpa using htrace
    have hunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp ha.isUnit
    have habs : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
    rw [hzero, mul_zero] at habs
    exact zero_ne_one habs
