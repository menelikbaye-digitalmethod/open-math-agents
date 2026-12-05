import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R1.H2.R1.H1
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R1_H2_R1.H1 := by
  intro ε C hε _hC
  have hlim : Filter.Tendsto (fun j : ℕ => (j : ℝ) ^ ε) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop C, Filter.eventually_gt_atTop 0] with j hj hj0
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj0
  calc C * (j : ℝ) ^ (-(1 + 2 * ε)) ≤
      (j : ℝ) ^ ε * (j : ℝ) ^ (-(1 + 2 * ε)) :=
        mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg hjR.le _)
    _ = (j : ℝ) ^ (-(1 + ε)) := by
      rw [← Real.rpow_add hjR]
      congr 1
      ring
