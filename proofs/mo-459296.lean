import OMAStatements.S_mo_459296

open OMA.S_mo_459296 NormedSpace
open scoped Matrix Matrix.Norms.Operator

private def slice (a b : ℝ) : Mat₂ := !![a, b; b, -a]

private theorem slice_sq (a b : ℝ) : slice a b * slice a b = (a ^ 2 + b ^ 2) • (1 : Mat₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slice, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private noncomputable def spectralHom (N : Mat₂) (hN : N * N = 1) : ℝ × ℝ →+* Mat₂ where
  toFun p := ((p.1 + p.2) / 2) • (1 : Mat₂) + ((p.1 - p.2) / 2) • N
  map_zero' := by simp
  map_one' := by norm_num
  map_add' p q := by
    rcases p with ⟨a, b⟩
    rcases q with ⟨c, d⟩
    change ((a + c + (b + d)) / 2) • (1 : Mat₂) + ((a + c - (b + d)) / 2) • N =
      (((a + b) / 2) • (1 : Mat₂) + ((a - b) / 2) • N) +
      (((c + d) / 2) • (1 : Mat₂) + ((c - d) / 2) • N)
    module
  map_mul' p q := by
    rcases p with ⟨a, b⟩
    rcases q with ⟨c, d⟩
    change ((a * c + b * d) / 2) • (1 : Mat₂) + ((a * c - b * d) / 2) • N =
      (((a + b) / 2) • (1 : Mat₂) + ((a - b) / 2) • N) *
      (((c + d) / 2) • (1 : Mat₂) + ((c - d) / 2) • N)
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hN]
    module

private theorem exp_pair (a b : ℝ) :
    exp (a, b) = (Real.exp a, Real.exp b) := by
  refine Prod.ext ?_ ?_
  · rw [Real.exp_eq_exp_ℝ]
    exact map_exp (RingHom.fst ℝ ℝ) continuous_fst (a, b)
  · rw [Real.exp_eq_exp_ℝ]
    exact map_exp (RingHom.snd ℝ ℝ) continuous_snd (a, b)

private theorem exp_slice (a b r : ℝ) (hr : r ≠ 0) (hs : a ^ 2 + b ^ 2 = r ^ 2) :
    exp (slice a b) = Real.cosh r • (1 : Mat₂) + (Real.sinh r / r) • slice a b := by
  let M := slice a b
  let N := r⁻¹ • M
  have hN : N * N = 1 := by
    dsimp [N]
    rw [smul_mul_assoc, mul_smul_comm, show M * M = (r ^ 2) • (1 : Mat₂) by
      exact (slice_sq a b).trans (by rw [hs]), smul_smul, smul_smul]
    have h : r⁻¹ * r⁻¹ * r ^ 2 = 1 := by field_simp
    rw [h, one_smul]
  let F := spectralHom N hN
  have hF : Continuous F := by
    change Continuous (fun p : ℝ × ℝ => ((p.1 + p.2) / 2) • (1 : Mat₂) + ((p.1 - p.2) / 2) • N)
    fun_prop
  have hEval : F (r, -r) = M := by
    change ((r + -r) / 2) • (1 : Mat₂) + ((r - -r) / 2) • (r⁻¹ • M) = M
    rw [show (r + -r) / 2 = 0 by ring, show (r - -r) / 2 = r by ring,
      zero_smul, zero_add, smul_smul, mul_inv_cancel₀ hr, one_smul]
  have h := (map_exp F hF (r, -r)).symm
  rw [hEval, exp_pair] at h
  change exp M = Real.cosh r • (1 : Mat₂) + (Real.sinh r / r) • M
  refine h.trans ?_
  change ((Real.exp r + Real.exp (-r)) / 2) • (1 : Mat₂) +
      ((Real.exp r - Real.exp (-r)) / 2) • (r⁻¹ • M) = _
  rw [Real.cosh_eq, Real.sinh_eq, smul_smul, div_eq_mul_inv ((Real.exp r - Real.exp (-r)) / 2) r]

private theorem symmetric_slice (a b : ℝ) : (slice a b).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slice]

private theorem trace_sum_exp (a b r : ℝ) (hr : r ≠ 0) (hs : a ^ 2 + b ^ 2 = r ^ 2) :
    (exp (slice a 0 + slice 0 b)).trace = 2 * Real.cosh r := by
  have hadd : slice a 0 + slice 0 b = slice a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [slice]
  rw [hadd, exp_slice a b r hr hs, Matrix.trace_fin_two]
  simp [slice]
  ring

private theorem trace_prod_exp (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (exp (slice a 0) * exp (slice 0 b)).trace = 2 * Real.cosh a * Real.cosh b := by
  rw [exp_slice a 0 a ha (by ring), exp_slice 0 b b hb (by ring), Matrix.trace_fin_two]
  simp [slice, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  ring

private theorem commutator_slice (a b : ℝ) :
    slice a 0 * slice 0 b - slice 0 b * slice a 0 = !![0, 2 * (a * b); -2 * (a * b), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slice] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_459296.main := by
  intro γ hγ ε hε
  let b := Real.log (1 + ε) / 2
  have hb : 0 < b := div_pos (Real.log_pos (by linarith)) (by norm_num)
  let a := γ / b
  have ha : a ≠ 0 := div_ne_zero hγ hb.ne'
  let r := Real.sqrt (a ^ 2 + b ^ 2)
  have hrsq : a ^ 2 + b ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hcosh : Real.cosh a ≤ Real.cosh r := Real.cosh_le_cosh.2 (by
    rw [abs_of_pos hr]
    exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg b)))
  have hsmall : Real.cosh b < 1 + ε := by
    have hc : Real.cosh b ≤ Real.exp b := by
      rw [Real.cosh_eq]
      have h := Real.exp_le_exp.mpr (show -b ≤ b by linarith)
      linarith
    have he := Real.exp_lt_exp.mpr (show b < Real.log (1 + ε) by
      dsimp [b]
      have := Real.log_pos (show 1 < 1 + ε by linarith)
      linarith)
    exact hc.trans_lt (by rwa [Real.exp_log (by linarith)] at he)
  refine ⟨slice a 0, slice 0 b, symmetric_slice a 0, symmetric_slice 0 b, ?_, ?_, ?_⟩
  · rw [commutator_slice, show a * b = γ by exact div_mul_cancel₀ γ hb.ne']
  · rw [trace_sum_exp a b r hr.ne' hrsq]
    positivity
  · rw [trace_prod_exp a b ha hb.ne', trace_sum_exp a b r hr.ne' hrsq]
    calc
      _ ≤ 2 * Real.cosh r * Real.cosh b :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcosh (by norm_num))
          (Real.cosh_pos _).le
      _ < (1 + ε) * (2 * Real.cosh r) := by
        rw [mul_comm (1 + ε)]
        exact mul_lt_mul_of_pos_left hsmall (by positivity)
