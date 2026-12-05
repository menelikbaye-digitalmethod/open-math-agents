import OMAReductions.R_Green2_green_2_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Green2_green_2_R1.H1 := by
  intro hcore
  filter_upwards [hcore, eventually_ge_atTop 1] with n hb hn A hA
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  set L : ℕ := Nat.log 2 n with hL
  have hlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hlogn : Real.log n < (L + 1 : ℝ) * Real.log 2 := by
    rw [show ((L + 1 : ℝ)) = ((L + 1 : ℕ) : ℝ) by push_cast; ring, ← Real.log_pow]
    exact Real.log_lt_log hnp (by exact_mod_cast hlt)
  have hlog2 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have h10 : 10 * Real.log n ≤ 7 * ((L : ℝ) + 1) := by nlinarith
  have hb' : (7 * ((L : ℝ) + 1)) ^ 100 ≤
      (10 : ℝ) ^ 100 * (Green2.maxRestrictedSumAvoidingSubsetSize A : ℝ) := by
    have := hb A hA
    exact_mod_cast this
  have hp := pow_le_pow_left₀ (by positivity) h10 100
  rw [mul_pow] at hp
  have hpos : (0 : ℝ) < 10 ^ 100 := by positivity
  show (Real.log n) ^ 100 ≤ (Green2.maxRestrictedSumAvoidingSubsetSize A : ℝ)
  nlinarith
