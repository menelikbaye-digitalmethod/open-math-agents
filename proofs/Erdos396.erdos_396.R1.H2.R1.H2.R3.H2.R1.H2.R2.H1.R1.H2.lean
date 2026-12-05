import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1

/-! Previous proof credited @dogaozden; shortened by @P46V using Codex.
Pull the Chebyshev and logarithm bounds back to natural-number indices directly. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2_H1_R1.H2 := by
  intro c _
  have h := tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (54 * (c : ℝ) * (Real.log 4 + 1))
  apply Filter.eventually_atTop.mp
  filter_upwards [h, hl, Filter.eventually_gt_atTop (1 : ℕ)] with N hpi hl hN
  simp only [Function.comp_apply] at hl
  rw [Nat.floor_natCast] at hpi
  have hcard : ((Finset.range N).filter Nat.Prime).card ≤ Nat.primeCounting N := by
    rw [← Nat.count_eq_card_filter_range]
    exact Nat.monotone_primeCounting' (Nat.le_succ N)
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hbound : (54 : ℝ) * c * Nat.primeCounting N ≤ N := by
    apply le_trans (mul_le_mul_of_nonneg_left hpi (by positivity))
    rw [← mul_div_assoc, div_le_iff₀ hlog]
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  exact (Nat.mul_le_mul_left (54 * c) hcard).trans (by exact_mod_cast hbound)
