import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R3.H2.R1.H2.R1.H1
-- Credit: @weed1231
-- Reuses weed1231's logarithmic comparison from PR 62516 on a distinct parent.

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R1.H1 := by
  intro m hm x hx
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hlog : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hshift : 0 < Real.log ((m : ℝ) + 3) := Real.log_pos (by linarith)
  have harg : (m : ℝ) + 3 ≤ (m : ℝ) * m := by nlinarith
  have hle := Real.log_le_log (by linarith : (0 : ℝ) < (m : ℝ) + 3) harg
  rw [Real.log_mul hm0.ne' hm0.ne'] at hle
  have hs : Real.log ((m : ℝ) + 3) ^ 2 ≤ 4 * Real.log (m : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (2 * Real.log (m : ℝ) - Real.log ((m : ℝ) + 3))]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    x * ((m : ℝ) * Real.log ((m : ℝ) + 3) ^ 2) ≤
        x * ((m : ℝ) * (4 * Real.log (m : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hm0.le) hx
    _ = 4 * x * ((m : ℝ) * Real.log (m : ℝ) ^ 2) := by ring
