import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22
import Mathlib


open Filter Asymptotics Real in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R22.H3 := by
  show (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / (N : ℝ).log)
  rw [isLittleO_iff]
  intro c hc
  have h1 := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).bound hc
  filter_upwards [h1, eventually_ge_atTop 3] with N hN hN3
  simp only [Function.comp_apply, id_eq] at hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlog : 0 < log (N : ℝ) := Real.log_pos hN1
  rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (by positivity)] at hN
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  rw [← mul_div_assoc, le_div_iff₀ hlog]
  linarith
