import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R2
import Mathlib

open Asymptotics Filter

lemma E3G_loglog (N : ℕ) (hN : 16 ≤ N) :
    0 < Real.log (Real.log N) ∧
    Real.log (Real.log N) ≤ 2 * (Nat.log 2 (Nat.log 2 N) : ℝ) := by
  set L := Nat.log 2 N with hL
  set M := Nat.log 2 L with hM
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL2 : 2 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hM1 : 1 ≤ M := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hlogN : 1 < Real.log N := by
    rw [Real.lt_log_iff_exp_lt hN0]
    have := Real.exp_one_lt_d9
    have : (16 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  refine ⟨Real.log_pos hlogN, ?_⟩
  have h1 : (N : ℝ) < 2 ^ (L + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N
  have h2 : Real.log N < (L + 1 : ℝ) := by
    have := Real.log_lt_log hN0 h1
    rw [Real.log_pow] at this
    push_cast at this
    have hL0 : (0 : ℝ) ≤ L := by positivity
    nlinarith
  have h3 : (L : ℝ) + 1 ≤ 2 ^ (M + 1) := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L
    exact_mod_cast this
  have h4 : Real.log (Real.log N) < Real.log ((L : ℝ) + 1) :=
    Real.log_lt_log (by linarith) h2
  have h5 : Real.log ((L : ℝ) + 1) ≤ (M + 1 : ℝ) := by
    have := Real.log_le_log (by positivity) h3
    rw [Real.log_pow] at this
    push_cast at this
    have hM0 : (0 : ℝ) ≤ M := by positivity
    nlinarith
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  linarith

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_gowers_R2.H1 := by
  intro hH k hk
  obtain ⟨j, C, N₀, hj, hb⟩ := hH k hk
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  refine ⟨(j : ℝ)⁻¹, by positivity, ?_⟩
  refine IsBigO.of_bound (2 * C) ?_
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 16, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_of_max_le_left hN
  have hN16 : 16 ≤ N := le_of_max_le_right hN
  obtain ⟨hll, hle⟩ := E3G_loglog N hN16
  set ll := Real.log (Real.log N) with hlldef
  set M := Nat.log 2 (Nat.log 2 N) with hMdef
  set r := Erdos3.r k N with hrdef
  have hbn := hb N hN0
  have hbr : (r : ℝ) ^ j * M ≤ (C : ℝ) ^ j * (N : ℝ) ^ j := by exact_mod_cast hbn
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hpow2 : (2 : ℝ) ≤ 2 ^ j := le_self_pow₀ (by norm_num) (by omega)
  have hkey : (r : ℝ) ^ j * ll ≤ (2 * C * N : ℝ) ^ j := by
    have hrj : (0 : ℝ) ≤ (r : ℝ) ^ j := by positivity
    have hCN : (0 : ℝ) ≤ (C : ℝ) ^ j * (N : ℝ) ^ j := by positivity
    calc (r : ℝ) ^ j * ll ≤ (r : ℝ) ^ j * (2 * M) := mul_le_mul_of_nonneg_left hle hrj
      _ = 2 * ((r : ℝ) ^ j * M) := by ring
      _ ≤ 2 * ((C : ℝ) ^ j * (N : ℝ) ^ j) := by linarith
      _ ≤ 2 ^ j * ((C : ℝ) ^ j * (N : ℝ) ^ j) := mul_le_mul_of_nonneg_right hpow2 hCN
      _ = (2 * C * N : ℝ) ^ j := by ring
  set t := ll ^ ((j : ℝ)⁻¹) with htdef
  have ht0 : 0 < t := Real.rpow_pos_of_pos hll _
  have htj : t ^ j = ll := Real.rpow_inv_natCast_pow hll.le (by omega)
  have hrt : (r : ℝ) * t ≤ 2 * C * N := by
    have h' : ((r : ℝ) * t) ^ j ≤ (2 * C * N : ℝ) ^ j := by rw [mul_pow, htj]; exact hkey
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).mp h'
  have hneg : ll ^ (-(j : ℝ)⁻¹) = t⁻¹ := by rw [Real.rpow_neg hll.le]
  rw [Real.norm_of_nonneg hr0, Real.norm_of_nonneg (by rw [hneg]; positivity), hneg]
  rw [show (2 * C : ℝ) * ((N : ℝ) * t⁻¹) = (2 * C * N) / t by field_simp]
  rw [le_div_iff₀ ht0]
  exact hrt
