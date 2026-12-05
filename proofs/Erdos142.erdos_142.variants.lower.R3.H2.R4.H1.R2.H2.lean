import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R2
import Mathlib

-- READY step Erdos142.erdos_142.variants.lower.R3.H2.R4.H1.R2.H2 | PR 76802 | by LB3 (claude-code, claude-opus-5-5)

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R2.H2 := by
  intro b C c ε hb hC hc hε
  have hL : 0 < Real.log b := Real.log_pos hb
  have ht : Tendsto (fun j : ℕ => ((j : ℝ) * Real.log b) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop.atTop_mul_const hL)
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / ε) c hc).comp ht
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < Real.log b ^ 2 / C by positivity))
  filter_upwards [hev, Filter.eventually_gt_atTop 0] with j hj hj0
  simp only [Function.comp] at hj
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
  have hjL : 0 < (j : ℝ) * Real.log b := by positivity
  have e1 : (((j : ℝ) * Real.log b) ^ ε) ^ (2 / ε) = ((j : ℝ) * Real.log b) ^ (2 : ℕ) := by
    rw [← Real.rpow_mul hjL.le, mul_div_cancel₀ _ hε.ne', ← Real.rpow_natCast]
    norm_num
  rw [e1] at hj
  have hE0 : 0 < Real.exp (-c * ((j : ℝ) * Real.log b) ^ ε) := Real.exp_pos _
  rw [lt_div_iff₀ hC] at hj
  have h2 : C * Real.exp (-c * ((j : ℝ) * Real.log b) ^ ε) * (j : ℝ) ^ 2 < 1 := by
    have hL2 : 0 < Real.log b ^ 2 := by positivity
    have key : (C * Real.exp (-c * ((j : ℝ) * Real.log b) ^ ε) * (j : ℝ) ^ 2) * Real.log b ^ 2
        < 1 * Real.log b ^ 2 := by
      have e2 : ((j : ℝ) * Real.log b) ^ 2 * Real.exp (-c * ((j : ℝ) * Real.log b) ^ ε) * C
          = (C * Real.exp (-c * ((j : ℝ) * Real.log b) ^ ε) * (j : ℝ) ^ 2) * Real.log b ^ 2 := by
        ring
      rw [← e2]
      linarith
    exact lt_of_mul_lt_mul_right key hL2.le
  rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
  linarith
