import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R1_H2_R1
-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R3.H2.R1.H2.R1
-- Credit: @muhuuh

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R1_H2_R1.H1 := by
  intro N S A B hA hB hS hpos hN4
  have hcard : S.card ≤ N := by
    have h := Finset.card_le_card hS
    rw [Nat.card_Icc] at h
    omega
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hpos
  have hx : (4 : ℝ) ≤ 4 * (N : ℝ) / (S.card : ℝ) := by
    rw [le_div_iff₀ hSpos]
    have h : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard
    linarith
  have hlog4 : (1 : ℝ) < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h := Real.exp_one_lt_d9
    linarith
  have hlogx : Real.log 4 ≤ Real.log (4 * (N : ℝ) / (S.card : ℝ)) :=
    Real.log_le_log (by norm_num) hx
  have hL1 : 1 ≤ Real.log (4 * (N : ℝ) / (S.card : ℝ)) := by linarith
  have hpow : Real.log (4 * (N : ℝ) / (S.card : ℝ)) ≤
      Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B := by
    calc Real.log (4 * (N : ℝ) / (S.card : ℝ))
        = Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B :=
          Real.rpow_le_rpow_of_exponent_le hL1 hB
  have hP1 : 1 ≤ Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B := le_trans hL1 hpow
  have hAx : Real.log 4 ≤ A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B := by
    nlinarith
  have hE : (4 : ℝ) ≤ Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) := by
    calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) := Real.exp_le_exp.mpr hAx
  have hEpos : (0 : ℝ) < Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) :=
    Real.exp_pos _
  rw [div_le_iff₀ hEpos]
  have hfloor : (N : ℝ) ≤ 4 * (((N - 1) / 2 : ℕ) : ℝ) := by
    have h : N ≤ 4 * ((N - 1) / 2) := by omega
    exact_mod_cast h
  have hM : (0 : ℝ) ≤ (((N - 1) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith
