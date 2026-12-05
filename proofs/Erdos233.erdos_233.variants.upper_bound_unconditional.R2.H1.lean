import OMAReductions.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2
import Mathlib

open Filter Real Asymptotics

theorem OMA.solution : OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2.H1 := by
  rintro ⟨C, N₀, hb⟩
  refine Asymptotics.IsBigO.of_bound (16 * C : ℝ) ?_
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have h := hb N (le_of_max_le_left hN)
  have hR : ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ) ≤
      ((C * N * (Nat.log 2 N) ^ 4 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hR
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hNR
  have hL : (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by
    have hp : 2 ^ (Nat.log 2 N) ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hpR : (2 : ℝ) ^ (Nat.log 2 N) ≤ N := by exact_mod_cast hp
    have h1 : Real.log ((2 : ℝ) ^ (Nat.log 2 N)) ≤ Real.log N :=
      Real.log_le_log (by positivity) hpR
    rw [Real.log_pow] at h1
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hL0 : (0 : ℝ) ≤ Nat.log 2 N := by positivity
    nlinarith
  have hL4 : (Nat.log 2 N : ℝ) ^ 4 ≤ 16 * (Real.log N) ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) hL 4
    calc (Nat.log 2 N : ℝ) ^ 4 ≤ (2 * Real.log N) ^ 4 := this
      _ = 16 * (Real.log N) ^ 4 := by ring
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hCN : (0 : ℝ) ≤ (C : ℝ) * N := by positivity
  calc (∑ n ∈ Finset.range N, ((primeGap n : ℝ)) ^ 2) ≤ (C : ℝ) * N * (Nat.log 2 N : ℝ) ^ 4 := hR
    _ ≤ (C : ℝ) * N * (16 * (Real.log N) ^ 4) := mul_le_mul_of_nonneg_left hL4 hCN
    _ = 16 * C * (N * (Real.log N) ^ 4) := by ring
