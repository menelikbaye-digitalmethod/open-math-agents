import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5
import Mathlib

open Erdos142

open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5.H1 := by
  intro θ C₀ m₀ hθ hC₀ hdyad N hN
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  -- choose m with 2^m ≤ N < 2^(m+1)
  set m := Nat.log 2 N with hm
  have hlow : 2 ^ m ≤ N := Nat.pow_log_le_self 2 hNpos.ne'
  have hhigh : N < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hm0 : m₀ ≤ m + 1 := by
    have : m₀ ≤ m := by
      rw [hm]
      exact Nat.le_log_of_pow_le (by norm_num) hN
    omega
  have hD := hdyad (m + 1) hm0
  set P : ℕ := 2 ^ (m + 1) with hP
  have hP2N : P ≤ 2 * N := by rw [hP, pow_succ]; omega
  have hPpos : (0 : ℝ) < (P : ℝ) := by rw [hP]; positivity
  have h4 : (r 4 N : ℝ) ≤ (r 4 P : ℝ) := by
    exact_mod_cast r_mono (k := 4) hhigh.le
  have h3 : (r 3 P : ℝ) ≤ 2 * (r 3 N : ℝ) := by
    have a1 : r 3 P ≤ r 3 (2 * N) := r_mono (k := 3) hP2N
    have a2 : r 3 (2 * N) ≤ 2 * r 3 N := r_double_le 3 N
    exact_mod_cast a1.trans a2
  have hNP : (N : ℝ) ≤ P := by exact_mod_cast hhigh.le
  have hP2Nr : (P : ℝ) ≤ 2 * N := by exact_mod_cast hP2N
  have hratio : (r 3 P : ℝ) / (P : ℝ) ≤ 2 * ((r 3 N : ℝ) / (N : ℝ)) := by
    rw [div_le_iff₀ hPpos]
    have hr0 : (0 : ℝ) ≤ (r 3 N : ℝ) / (N : ℝ) := by positivity
    calc (r 3 P : ℝ) ≤ 2 * (r 3 N : ℝ) := h3
      _ = 2 * ((r 3 N : ℝ) / N) * N := by field_simp
      _ ≤ 2 * ((r 3 N : ℝ) / N) * P := mul_le_mul_of_nonneg_left hNP (by positivity)
  have hpow : ((r 3 P : ℝ) / (P : ℝ)) ^ θ ≤
      (2 : ℝ) ^ θ * ((r 3 N : ℝ) / (N : ℝ)) ^ θ := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hratio hθ.le
  have hR0 : (0 : ℝ) ≤ ((r 3 N : ℝ) / (N : ℝ)) ^ θ := Real.rpow_nonneg (by positivity) _
  have h2θ : (0 : ℝ) < (2 : ℝ) ^ θ := Real.rpow_pos_of_pos (by norm_num) _
  calc (r 4 N : ℝ) ≤ (r 4 P : ℝ) := h4
    _ ≤ C₀ * (P : ℝ) * ((r 3 P : ℝ) / (P : ℝ)) ^ θ := hD
    _ ≤ C₀ * (P : ℝ) * ((2 : ℝ) ^ θ * ((r 3 N : ℝ) / (N : ℝ)) ^ θ) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ C₀ * (2 * N) * ((2 : ℝ) ^ θ * ((r 3 N : ℝ) / (N : ℝ)) ^ θ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hP2Nr hC₀.le
    _ = (2 * (2 : ℝ) ^ θ * C₀) * (N : ℝ) * ((r 3 N : ℝ) / (N : ℝ)) ^ θ := by ring
