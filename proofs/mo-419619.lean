import OMAStatements.S_mo_419619
import Mathlib

open OMA.S_mo_419619

private lemma dx (m : ℕ) (x y : ℝ) : deriv (fun s => mode m s y) x =
    Real.sqrt (2 / Real.pi) * (Real.cos (m*x) * m) := by
  exact (((Real.hasDerivAt_sin _).comp x ((hasDerivAt_id x).const_mul (m:ℝ))).const_mul _).deriv.trans (by simp)

theorem OMA.solution : type_of% @OMA.S_mo_419619.main := by
  have hp := Real.pi_pos
  have ha : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.2 (by positivity)
  constructor
  · intro m hm
    have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    refine ⟨fun _ _ => rfl, ?_, ?_, ?_⟩
    · intro y
      simp [mode, Real.sin_nat_mul_pi]
    · intro x y
      unfold lap
      simp only [dx]
      have hd := (((((Real.hasDerivAt_cos _).comp x ((hasDerivAt_id x).const_mul (m:ℝ))).mul_const (m:ℝ)).const_mul (Real.sqrt (2 / Real.pi)))).deriv
      simp only [id_eq, mul_one, Function.comp_apply] at hd
      have hy : deriv (mode m x) = fun _ => 0 := deriv_const' _
      rw [hd, hy, deriv_const]
      simp only [mode, add_zero]
      ring
    · simp only [mode, mul_pow, intervalIntegral.integral_const, sub_zero, one_smul, intervalIntegral.integral_const_mul]
      rw [Real.sq_sqrt (by positivity), intervalIntegral.integral_comp_mul_left (fun t => Real.sin t ^ 2) hm', integral_sin_sq]
      simp [Real.sin_nat_mul_pi, smul_eq_mul]
      field_simp
  · rintro ⟨C,h⟩
    obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (C / Real.sqrt (2 / Real.pi)))
    have hm0 : 0 < (m:ℝ) := lt_of_le_of_lt (le_max_left ..) hm
    have hh := h m (by exact_mod_cast hm0)
    simp only [pairing, dx, mul_zero, Real.cos_zero, one_mul, intervalIntegral.integral_const, sub_zero, one_smul, abs_neg, abs_mul, abs_of_pos ha, abs_of_pos hm0] at hh
    have hh' := (div_lt_iff₀ ha).mp (lt_of_le_of_lt (le_max_right ..) hm)
    linarith [mul_comm (m:ℝ) (Real.sqrt (2 / Real.pi))]
