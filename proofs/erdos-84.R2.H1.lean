import OMAReductions.R_erdos_84_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_erdos_84_R2.H1 := by
  unfold OMA.R_erdos_84_R2.H1
  rintro ⟨h1, h2⟩
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h1 k)
    refine ⟨N, fun n hn => ?_⟩
    have hkey : ((k : ℝ) + 1) * (OMA.S_erdos_84.numCycleSets n : ℝ) < 2 ^ n := by exact_mod_cast hN n hn
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have hf0 : (0 : ℝ) ≤ (OMA.S_erdos_84.numCycleSets n : ℝ) := Nat.cast_nonneg _
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ h2n]
    have h3 : (OMA.S_erdos_84.numCycleSets n : ℝ) < 1 / ((k : ℝ) + 1) * 2 ^ n := by
      rw [one_div_mul_eq_div, lt_div_iff₀ hk1]
      linarith [mul_comm ((k : ℝ) + 1) (OMA.S_erdos_84.numCycleSets n : ℝ)]
    calc (OMA.S_erdos_84.numCycleSets n : ℝ) < 1 / ((k : ℝ) + 1) * 2 ^ n := h3
      _ < ε * 2 ^ n := mul_lt_mul_of_pos_right hk h2n
  · rw [Filter.tendsto_atTop]
    intro b
    obtain ⟨M, hM⟩ := exists_nat_ge b
    filter_upwards [h2 M] with n hn
    have hn' : ((M : ℝ)) ^ 2 * 2 ^ n ≤ (OMA.S_erdos_84.numCycleSets n : ℝ) ^ 2 := by exact_mod_cast hn
    have hs0 : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
    have hsq : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = 2 ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      first
        | norm_num
        | (rw [show (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast])
    have key : (M : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (OMA.S_erdos_84.numCycleSets n : ℝ) := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (Nat.cast_nonneg _)
      rw [mul_pow, hsq]
      exact hn'
    show b ≤ (OMA.S_erdos_84.numCycleSets n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 2)
    rw [le_div_iff₀ hs0]
    have := mul_le_mul_of_nonneg_right hM hs0.le
    linarith
