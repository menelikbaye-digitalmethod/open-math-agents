import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R3
open Filter
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R3.H1 := by
  intro C δ hC hδ
  have hL : Filter.Tendsto (fun p : ℕ => Real.log (p : ℝ) ^ (δ / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop 3, hL.eventually_ge_atTop C] with p hp3 hLC
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hexp1 : Real.exp 1 < (p : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hpR
  have hlog_pos : 0 < Real.log (p : ℝ) := lt_trans zero_lt_one ((Real.lt_log_iff_exp_lt (by linarith)).mpr hexp1)
  have hsplit : Real.log (p : ℝ) ^ (1 + δ) =
      Real.log (p : ℝ) ^ (1 + δ / 2) * Real.log (p : ℝ) ^ (δ / 2) := by
    rw [← Real.rpow_add hlog_pos]; congr 1; ring
  have hA : 0 < Real.log (p : ℝ) ^ (1 + δ / 2) := Real.rpow_pos_of_pos hlog_pos _
  have hB : 0 < Real.log (p : ℝ) ^ (δ / 2) := Real.rpow_pos_of_pos hlog_pos _
  calc C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + δ)
      = ((p : ℝ) / Real.log (p : ℝ) ^ (1 + δ / 2)) * (C / Real.log (p : ℝ) ^ (δ / 2)) := by
        rw [hsplit, div_mul_div_comm, mul_comm (p : ℝ) C]
    _ ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + δ / 2) := by
        apply mul_le_of_le_one_right (by positivity)
        rwa [div_le_one hB]
