import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H1.R2.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H1.R2.H2.R1.H2.R2
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1_H2_R2.H1 := by
  intro N x hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 1 < N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one hN1
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  rw [Nat.ceil_le, ← Real.le_log_iff_exp_le hNpos,
    ← Real.le_log_iff_exp_le hlogpos]
