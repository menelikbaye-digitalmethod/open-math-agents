import OMAStatements.S_mo_358444

open Matrix OMA.S_mo_358444

theorem mo358444_restriction (t : ℚ) :
    restriction t = !![-2 * t, 4 - 2 * t; 4 - 2 * t, -8] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [restriction, basis, scaledPotential, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem mo358444_det (t : ℚ) : (restriction t).det = 4 * denominator t := by
  rw [mo358444_restriction, Matrix.det_fin_two_of, denominator]
  ring

theorem mo358444_inverse (t : ℚ) (ht : denominator t ≠ 0) :
    (restriction t)⁻¹ =
      (4 * denominator t)⁻¹ • !![-8, -(4 - 2 * t); -(4 - 2 * t), -2 * t] := by
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.adjugate_fin_two_of (-2 * t) (4 - 2 * t) (4 - 2 * t) (-8)]
  · rw [← mo358444_restriction, Matrix.smul_mul, Matrix.adjugate_mul,
      mo358444_det, smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) ht), one_smul]

theorem OMA.solution : type_of% @OMA.S_mo_358444.main := by
  have hzero : denominator 0 ≠ 0 := by norm_num [denominator]
  have factorization (t : ℚ) (ht : denominator t ≠ 0) :
      transition t = 1 + t • (basis * (restriction t)⁻¹ * basisᵀ) := by
    rw [mo358444_inverse t ht]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [transition, basis, Matrix.vecMul, dotProduct, Fin.sum_univ_succ] <;>
      field_simp [ht] <;> (try unfold denominator) <;> ring
  exact ⟨by rw [mo358444_det]; exact mul_ne_zero (by norm_num) hzero,
    factorization, by simpa using factorization 0 hzero⟩
