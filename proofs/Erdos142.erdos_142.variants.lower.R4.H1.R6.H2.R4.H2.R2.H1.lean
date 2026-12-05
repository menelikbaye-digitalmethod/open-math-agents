import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4_H2_R2
import Mathlib
-- Step Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R4.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R4.H2.R2
-- Credit: @weed1231

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4_H2_R2.H1 := by
  intro f ε C hε hf hev
  have hs : Summable (fun j : ℕ => C * ((j : ℝ) ^ (1 + ε))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left C
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [hev, eventually_gt_atTop 0] with j hj hj0
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj0
  have hA : 0 < (j : ℝ) ^ ε := Real.rpow_pos_of_pos hjpos _
  have hB : 0 < (j : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hjpos _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA.le (hf j))]
  have e : (j : ℝ) ^ (1 + 2 * ε) = (j : ℝ) ^ ε * (j : ℝ) ^ (1 + ε) := by
    rw [← Real.rpow_add hjpos]; ring_nf
  calc (j : ℝ) ^ ε * f j ≤ (j : ℝ) ^ ε * (C / (j : ℝ) ^ (1 + 2 * ε)) :=
        mul_le_mul_of_nonneg_left hj hA.le
    _ = C * ((j : ℝ) ^ (1 + ε))⁻¹ := by
        rw [e]; field_simp
