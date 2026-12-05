import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R3_H2_R2
import Mathlib
-- Step Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R3.H2.R2
-- Credit: @weed1231

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R3_H2_R2.H1 := by
  intro C δ hδ
  have hj : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun j : ℕ => (j : ℝ) ^ δ) atTop atTop := (tendsto_rpow_atTop hδ).comp hj
  filter_upwards [hj.eventually_gt_atTop 0, hpow.eventually_ge_atTop (max C 1)] with j hL hLd
  have hA : 0 < (j : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos hL _
  have hB : 0 < (j : ℝ) ^ δ := Real.rpow_pos_of_pos hL _
  have hsplit : (j : ℝ) ^ (1 + 2 * δ) = (j : ℝ) ^ (1 + δ) * (j : ℝ) ^ δ := by
    rw [← Real.rpow_add hL]; ring_nf
  have hp0 : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
  have hC : C ≤ (j : ℝ) ^ δ := le_trans (le_max_left _ _) hLd
  rw [hsplit, div_le_div_iff₀ (mul_pos hA hB) hA]
  have h1 : C * (2 : ℝ) ^ j ≤ (j : ℝ) ^ δ * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_right hC hp0
  nlinarith [mul_le_mul_of_nonneg_left h1 hA.le]
