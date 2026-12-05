import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2_H1_R2
import Mathlib

/-! Above the density cutoff, the exponent penalty grows at most as a constant
times the square root of the logarithm of the interval length. -/

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R2_H1_R2.H2 := by
  intro A p hA hp
  let e : ℝ := (1 / 2) / p
  have he : 0 < e := div_pos (by norm_num) hp
  have hep : e * p = 1 / 2 := div_mul_cancel₀ _ hp.ne'
  refine ⟨e, he, ?_⟩
  have hlogTendsto : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrtTendsto : Tendsto (fun N : ℕ => (log (N : ℝ)) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlogTendsto
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlogTendsto.eventually_ge_atTop 1,
    hsqrtTendsto.eventually_gt_atTop (A * (2 : ℝ) ^ p)] with N hN hlog hlarge
  intro s hsN hcut
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hspos : 0 < (s : ℝ) := (mul_pos (exp_pos _) hNpos).trans hcut
  have hlogpos : 0 < log (N : ℝ) := zero_lt_one.trans_le hlog
  have hlogRatio : log ((N : ℝ) / s) < (log (N : ℝ)) ^ e := by
    have h := (lt_log_iff_exp_lt (div_pos hspos hNpos)).2 ((lt_div_iff₀ hNpos).2 hcut)
    rw [log_div hspos.ne' hNpos.ne'] at h
    rw [log_div hNpos.ne' hspos.ne']
    linarith
  have hbase : 0 ≤ 1 + log ((N : ℝ) / s) :=
    add_nonneg zero_le_one (log_nonneg ((one_le_div₀ hspos).2 (by exact_mod_cast hsN)))
  have hpow : 1 ≤ (log (N : ℝ)) ^ e := one_le_rpow hlog he.le
  have hpenalty : A * (1 + log ((N : ℝ) / s)) ^ p < log (N : ℝ) := calc
    _ ≤ A * (2 * (log (N : ℝ)) ^ e) ^ p :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow hbase (by linarith) hp.le) hA.le
    _ = (A * (2 : ℝ) ^ p) * (log (N : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (rpow_nonneg hlogpos.le _),
        ← rpow_mul hlogpos.le, hep, mul_assoc]
    _ < (log (N : ℝ)) ^ (1 / 2 : ℝ) * (log (N : ℝ)) ^ (1 / 2 : ℝ) :=
      mul_lt_mul_of_pos_right hlarge (rpow_pos_of_pos hlogpos _)
    _ = log (N : ℝ) := by
      rw [← rpow_add hlogpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, rpow_one]
  have hexponent : 0 < -A * (1 + log ((N : ℝ) / s)) ^ p + log (N : ℝ) := by
    linarith only [hpenalty]
  have hfactor := exp_lt_exp.mpr hexponent
  rw [exp_zero, exp_add, exp_log hNpos] at hfactor
  simpa only [one_mul, mul_assoc, ← pow_two] using mul_lt_mul_of_pos_right hfactor hNpos
