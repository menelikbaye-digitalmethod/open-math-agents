import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R1.H1.R1.H2.R1.H1
-- Credit: @weed1231

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro a A c x ha ha1 hA hc hax
  have hax0 : 0 < a * x := lt_of_lt_of_le zero_lt_one hax
  have hmul : a * x ≤ x := by aesop
  have hlog : Real.log (a * x) ≤ Real.log x := Real.log_le_log hax0 hmul
  have hp : Real.log (a * x) ^ A ≤ Real.log x ^ A :=
    Real.rpow_le_rpow (Real.log_nonneg hax) hlog hA
  apply Real.exp_le_exp.mpr
  have hprod := mul_le_mul_of_nonneg_left hp hc
  linarith
