import OMAReductions.R_Erdos536_erdos_536_R2
import Mathlib

-- Step Erdos536.erdos_536.R2.H1: hypothesis H1 of reduction Erdos536.erdos_536.R2
-- Credit: @muhuuh
-- For ε > 0 pick a natural k > 1/ε; then ε·N ≤ |A| gives N ≤ k·|A|, and the core applies.

open Filter

theorem OMA.solution : OMA.R_Erdos536_erdos_536_R2.H1 := by
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkR : (0 : ℝ) < k := lt_trans (one_div_pos.mpr hε) hk
  have hkpos : 0 < k := by exact_mod_cast hkR
  have hk' : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
  obtain ⟨N₀, hN₀⟩ := h k hkpos
  filter_upwards [eventually_ge_atTop N₀] with N hN
  intro A hA hcard
  apply hN₀ N hN A hA
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hreal : (N : ℝ) ≤ (k : ℝ) * (A.card : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hcard hk0]
  exact_mod_cast hreal
