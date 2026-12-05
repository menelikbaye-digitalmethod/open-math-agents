import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R2.H2 := by
  intro C p t
  set B : ℕ := t + 2 * p + 1
  have hB : 0 < B := by omega
  have htend := tendsto_pow_const_div_const_pow_of_one_lt C (show (1 : ℝ) < 2 by norm_num)
  have hpos : (0 : ℝ) < 1 / ((B : ℝ) ^ C + 1) := by positivity
  have hev : ∀ᶠ L : ℕ in atTop, (L : ℝ) ^ C / (2 : ℝ) ^ L < 1 / ((B : ℝ) ^ C + 1) :=
    htend.eventually (gt_mem_nhds hpos)
  rw [eventually_atTop] at hev ⊢
  obtain ⟨L0, hL0⟩ := hev
  refine ⟨2 ^ max L0 1, ?_⟩
  intro m hm
  set L : ℕ := Nat.log 2 (m + 1)
  have hL_ge : max L0 1 ≤ L := Nat.le_log_of_pow_le (by decide) (by omega)
  have hL0' : L0 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL_ge
  refine ⟨t + p * (L + 1), by omega, ?_, ?_⟩
  · have h1 : m + 1 ≤ 2 ^ (L + 1) := (Nat.lt_pow_succ_log_self (by decide) (m + 1)).le
    calc (m + 1) ^ p ≤ (2 ^ (L + 1)) ^ p := Nat.pow_le_pow_left h1 p
      _ = 2 ^ ((L + 1) * p) := (pow_mul 2 (L + 1) p).symm
      _ = 2 ^ (p * (L + 1)) := by rw [mul_comm]
      _ ≤ 2 ^ (t + p * (L + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  · have hlt := hL0 L hL0'
    have h2Lpos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have hBCpos : (0 : ℝ) < (B : ℝ) ^ C + 1 := by positivity
    have hmul : ((B : ℝ) ^ C + 1) * (L : ℝ) ^ C < (2 : ℝ) ^ L := by
      have h1 := (div_lt_div_iff₀ h2Lpos hBCpos).mp hlt
      linarith
    have hLC : (1 : ℝ) ≤ (L : ℝ) ^ C := one_le_pow₀ (by exact_mod_cast hL1)
    have hreal : ((B ^ C * L ^ C + 1 : ℕ) : ℝ) < ((2 ^ L : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have hnat : B ^ C * L ^ C + 1 ≤ 2 ^ L := le_of_lt (by exact_mod_cast hreal)
    have hs_le : t + p * (L + 1) ≤ B * L := by
      have h1 : t ≤ t * L := Nat.le_mul_of_pos_right t (by omega)
      have h2 : p * (L + 1) ≤ 2 * p * L := by nlinarith
      have h3 : B * L = t * L + 2 * p * L + L := by simp [B]; ring
      omega
    have hsC : (t + p * (L + 1)) ^ C ≤ B ^ C * L ^ C := by
      calc (t + p * (L + 1)) ^ C ≤ (B * L) ^ C := Nat.pow_le_pow_left hs_le C
        _ = B ^ C * L ^ C := mul_pow B L C
    have hpow : 2 ^ L ≤ m + 1 := Nat.pow_log_le_self 2 (by omega)
    omega
