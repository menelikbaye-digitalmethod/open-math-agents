import OMAReductions.R_Erdos878_erdos_878_parts_vi_R1_H2_R1
import Mathlib

/-!
# Erdos878.erdos_878.parts.vi.R1.H2.R1.H1: iterated dyadic logs against iterated real logs

Let a, b, c be the three iterated Nat.log 2 of k. For k ≥ 2^16, c ≥ 2, and with P = 2^c we have
2^(2^P) ≤ k. So log log k ≥ P log 2 + log log 2 ≥ P/2, log log log k ≥ (c - 1) log 2, and
4 (c - 1) log 2 ≥ c.
-/

open Filter

theorem OMA.solution : OMA.R_Erdos878_erdos_878_parts_vi_R1_H2_R1.H1 := by
  filter_upwards [eventually_ge_atTop (2 ^ 16)] with k hk
  set a := Nat.log 2 k with ha
  set b := Nat.log 2 a with hb
  set c := Nat.log 2 b with hc
  have ha16 : 16 ≤ a := Nat.le_log_of_pow_le (by norm_num) hk
  have hb4 : 4 ≤ b := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hc2 : 2 ≤ c := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have h2c : 2 ^ c ≤ b := Nat.pow_log_le_self 2 (by omega)
  have h2b : 2 ^ b ≤ a := Nat.pow_log_le_self 2 (by omega)
  have h2a : 2 ^ a ≤ k := Nat.pow_log_le_self 2 (by omega)
  set P := 2 ^ c with hP
  have hP4 : 4 ≤ P := by
    have : 2 ^ 2 ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc2
    omega
  have hPa : 2 ^ P ≤ a := le_trans (Nat.pow_le_pow_right (by norm_num) h2c) h2b
  have hPk : 2 ^ (2 ^ P) ≤ k := le_trans (Nat.pow_le_pow_right (by norm_num) hPa) h2a
  have L1 := Real.log_two_gt_d9
  have L2 := Real.log_two_lt_d9
  have hL0 : 0 < Real.log 2 := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  -- log k ≥ 2^P log 2
  have hlk : (2 : ℝ) ^ P * Real.log 2 ≤ Real.log k := by
    have h1 : Real.log ((2 : ℝ) ^ (2 ^ P)) ≤ Real.log k :=
      Real.log_le_log (by positivity) (by exact_mod_cast hPk)
    rw [Real.log_pow] at h1
    push_cast at h1
    exact h1
  -- log log k ≥ P/2
  have hPR : (4 : ℝ) ≤ P := by exact_mod_cast hP4
  have hllk : (P : ℝ) / 2 ≤ Real.log (Real.log k) := by
    have h1 : Real.log ((2 : ℝ) ^ P * Real.log 2) ≤ Real.log (Real.log k) :=
      Real.log_le_log (by positivity) hlk
    rw [Real.log_mul (by positivity) (ne_of_gt hL0), Real.log_pow] at h1
    have h2 : 1 - (Real.log 2)⁻¹ ≤ Real.log (Real.log 2) := Real.one_sub_inv_le_log_of_pos hL0
    have h3 : (Real.log 2)⁻¹ ≤ 1.45 := by
      rw [inv_le_comm₀ hL0 (by norm_num)]
      norm_num
      linarith
    nlinarith
  -- log log log k ≥ (c - 1) log 2
  have hPc : (P : ℝ) = (2 : ℝ) ^ c := by rw [hP]; push_cast; rfl
  have hlllk : ((c : ℝ) - 1) * Real.log 2 ≤ Real.log (Real.log (Real.log k)) := by
    have h1 : Real.log ((P : ℝ) / 2) ≤ Real.log (Real.log (Real.log k)) :=
      Real.log_le_log (by positivity) hllk
    rw [Real.log_div (by positivity) (by norm_num), hPc, Real.log_pow] at h1
    linarith
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc2
  nlinarith
