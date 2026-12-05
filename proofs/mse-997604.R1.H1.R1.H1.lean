import OMAReductions.R_mse_997604_R1_H1_R1

theorem OMA.solution : OMA.R_mse_997604_R1_H1_R1.H1 := by
  intro a b ha hab
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    linarith only [h]
  have hla : (1 : ℝ) / 2 ≤ Real.log a :=
    hl2.trans (Real.log_le_log (by norm_num) ha)
  have hlab : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have hda : 0 < 160 * Real.log a := by linarith
  have hdb : 0 < 160 * Real.log b := by linarith
  have hcoef : 0 ≤ (1 : ℝ) / 4 - 1 / (160 * Real.log a) := by
    apply sub_nonneg.mpr
    apply (div_le_div_iff₀ hda (by norm_num : (0 : ℝ) < 4)).mpr
    linarith
  have hrecip : (1 : ℝ) / (160 * Real.log b) ≤ 1 / (160 * Real.log a) := by
    apply (div_le_div_iff₀ hdb hda).mpr
    nlinarith
  calc
    a / 4 - a / (160 * Real.log a) =
        a * (1 / 4 - 1 / (160 * Real.log a)) := by ring
    _ ≤ b * (1 / 4 - 1 / (160 * Real.log a)) := mul_le_mul_of_nonneg_right hab hcoef
    _ ≤ b * (1 / 4 - 1 / (160 * Real.log b)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hrecip _) hb0.le
    _ = b / 4 - b / (160 * Real.log b) := by ring
