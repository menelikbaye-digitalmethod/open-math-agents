import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2_H2_R2
import Mathlib
-- Step Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H2.R2.H2.R2
-- Credit: @weed1231

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2_H2_R2.H1 := by
  intro C
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (max (32 * C) 1)] with N hN
  have hL : 0 < Real.log (N : ℝ) := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hN)
  have hC : 32 * C ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hN
  have hp0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have e : 32 * (C * (N : ℝ) / Real.log (N : ℝ) ^ 5) * Real.log (N : ℝ) ^ 4 =
      (32 * C) * (N : ℝ) / Real.log (N : ℝ) := by
    field_simp
  rw [e, div_le_iff₀ hL]
  nlinarith [mul_le_mul_of_nonneg_right hC hp0]
