import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R2_H1_R1.H2 := by
  intro A c ε hA hc hε
  let K := 1 + |Real.log A|
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨(Real.log K - Real.log c - 2 * Real.log (ε / 2)) / ε, ?_⟩
  intro x y hx hy hbound
  have hx' : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  let m := max 2 (Real.log (2 * x / y))
  have hm : 2 ≤ m := le_max_left _ _
  have hm' : 0 < m := by linarith
  have hlog := Real.log_le_log hy hbound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_mul hA.ne' hx'.ne'] at hlog
  have hr : Real.log (2 * x / y) ≤ m := le_max_right _ _
  rw [Real.log_div (by positivity) hy.ne', Real.log_mul (by norm_num) hx'.ne'] at hr
  have hp : c * (Real.log x) ^ ε ≤ K * m := by
    dsimp [K]
    nlinarith [le_abs_self (Real.log A), abs_nonneg (Real.log A),
      Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num),
      mul_nonneg (abs_nonneg (Real.log A)) (show 0 ≤ m - 1 by linarith)]
  have hp' := Real.log_le_log (by positivity) hp
  rw [Real.log_mul hc.ne' (by positivity), Real.log_rpow hlx,
    Real.log_mul hK.ne' hm'.ne'] at hp'
  let s := m ^ (1 / 2 : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos hm' _
  have ht := Real.log_le_sub_one_of_pos (mul_pos (half_pos hε) hs)
  rw [Real.log_mul (half_pos hε).ne' hs.ne'] at ht
  dsimp [s] at ht
  rw [Real.log_rpow hm'] at ht
  change Real.log (Real.log x) < m ^ (1 / 2 : ℝ) + _
  apply (sub_lt_iff_lt_add').mp
  apply (lt_div_iff₀ hε).2
  nlinarith only [ht, hp']
