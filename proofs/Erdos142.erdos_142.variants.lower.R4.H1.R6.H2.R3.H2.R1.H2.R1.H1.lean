import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1_H2_R1.H1 := by
  intro C δ hδ
  have htend : Filter.Tendsto (fun p : ℕ => (Real.log (p : ℝ)) ^ δ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [htend.eventually_gt_atTop (max C 1), Filter.eventually_ge_atTop 3] with p hp hp3
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hC_le : C ≤ (Real.log (p : ℝ)) ^ δ := (le_max_left C 1).trans hp.le
  have hsplit : (Real.log (p : ℝ)) ^ (1 + 2 * δ) =
      (Real.log (p : ℝ)) ^ (1 + δ) * (Real.log (p : ℝ)) ^ δ := by
    rw [← Real.rpow_add hlog_pos]; congr 1; ring
  rw [hsplit]
  have hp1 : 0 < (Real.log (p : ℝ)) ^ (1 + δ) := Real.rpow_pos_of_pos hlog_pos _
  have hp2 : 0 < (Real.log (p : ℝ)) ^ δ := Real.rpow_pos_of_pos hlog_pos _
  rw [div_le_div_iff₀ (mul_pos hp1 hp2) hp1]
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have h1 : C * (p : ℝ) ≤ (p : ℝ) * (Real.log (p : ℝ)) ^ δ := by nlinarith
  nlinarith
