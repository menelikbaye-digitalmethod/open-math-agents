import OMAStatements.S_mo_359023

open OMA.S_mo_359023

namespace OMA.Am25_359023

lemma row_bound (U : Matrix (Fin 2) (Fin 2) ℂ) (h : U * star U = 1) (i : Fin 2) :
    ‖U i 0‖ + ‖U i 1‖ ≤ Real.sqrt 2 := by
  have h1 := congrFun (congrFun h i) i
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply_eq] at h1
  have h2 : ‖U i 0‖ ^ 2 + ‖U i 1‖ ^ 2 = 1 := by
    have h3 := congrArg Complex.re h1
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h3
    have h4 : (U i 0 * (starRingEnd ℂ) (U i 0) + U i 1 * (starRingEnd ℂ) (U i 1)) = ((‖U i 0‖ ^ 2 + ‖U i 1‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      push_cast; ring
    have h5 : ((‖U i 0‖ ^ 2 + ‖U i 1‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← h4]; simpa using h1
    exact_mod_cast h5
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (‖U i 0‖ - ‖U i 1‖)]

end OMA.Am25_359023

open OMA.Am25_359023 in
theorem OMA.solution : type_of% @OMA.S_mo_359023.main := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : (0:ℝ) < Real.sqrt 2 := by positivity
  constructor
  · refine ⟨!![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹;
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -((Real.sqrt 2 : ℝ) : ℂ)⁻¹], ?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      have hc : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by exact_mod_cast hs
      have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> field_simp <;> linear_combination (-1 : ℂ) * hc
    · have hn : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ = (Real.sqrt 2)⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      simp [Fin.sum_univ_two, hn]
      field_simp
      nlinarith
  · rintro x ⟨U, hU, rfl⟩
    rw [Matrix.mem_unitaryGroup_iff] at hU
    simp only [Fin.sum_univ_two]
    have a := row_bound U hU 0
    have b := row_bound U hU 1
    linarith
