import OMAReductions.R_Erdos368_erdos_368_upper_bound_R2
import Mathlib

-- Step Erdos368.erdos_368.upper_bound.R2.H1: hypothesis H1 of reduction Erdos368.erdos_368.upper_bound.R2
-- Credit: @muhuuh
-- Pick j with 1/j < ε. With L = ⌊log₃ n⌋ ≤ log n (log 3 > 1) and n ≥ 3 (log n ≥ 1):
-- F^j < L^(2j+1) = (L^(2+1/j))^j gives F < L^(2+1/j) ≤ (log n)^(2+1/j) ≤ (log n)^(2+ε).

open Filter

namespace OMA.B1Erdos368

theorem log_three_gt_one : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  norm_num at this
  linarith

theorem natLog_le_log (n : ℕ) (hn : n ≠ 0) : ((Nat.log 3 n : ℕ) : ℝ) ≤ Real.log n := by
  have h1 : ((3 : ℝ) ^ (Nat.log 3 n)) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 3 hn
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 := log_three_gt_one
  have h4 : (0 : ℝ) ≤ ((Nat.log 3 n : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem pow_eq (L : ℝ) (hL : 0 ≤ L) (j : ℕ) (hj : 1 ≤ j) :
    (L ^ ((2 : ℝ) + 1 / (j : ℝ))) ^ j = L ^ (2 * j + 1) := by
  have hj0 : (j : ℝ) ≠ 0 := by
    have : (0 : ℝ) < j := by exact_mod_cast hj
    exact this.ne'
  rw [← Real.rpow_natCast (L ^ ((2 : ℝ) + 1 / (j : ℝ))) j, ← Real.rpow_mul hL,
    ← Real.rpow_natCast L (2 * j + 1)]
  congr 1
  have hinv : (j : ℝ)⁻¹ * (j : ℝ) = 1 := inv_mul_cancel₀ hj0
  push_cast
  linear_combination hinv

theorem bridge (F : ℕ → ℕ)
    (h : ∀ j : ℕ, 1 ≤ j → ∀ N : ℕ, ∃ n ≥ N, F n ^ j < (Nat.log 3 n) ^ (2 * j + 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, (F n : ℝ) < Real.log n ^ (2 + ε) := by
  intro ε hε
  obtain ⟨j0, hj0⟩ := exists_nat_one_div_lt hε
  have hjε : (1 : ℝ) / ((j0 + 1 : ℕ) : ℝ) < ε := by push_cast; exact hj0
  rw [Filter.frequently_atTop]
  intro a
  obtain ⟨n, hn, hF⟩ := h (j0 + 1) (by omega) (max a 3)
  refine ⟨n, le_of_max_le_left hn, ?_⟩
  have hn3 : 3 ≤ n := le_of_max_le_right hn
  have hn0 : n ≠ 0 := by omega
  set j := j0 + 1 with hj
  set L : ℝ := ((Nat.log 3 n : ℕ) : ℝ) with hLdef
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  have hLlog : L ≤ Real.log n := natLog_le_log n hn0
  have hlog1 : 1 ≤ Real.log n := by
    have h3 : Real.log 3 ≤ Real.log n :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn3)
    linarith [log_three_gt_one]
  have hcast : (F n : ℝ) ^ j < L ^ (2 * j + 1) := by
    rw [hLdef]
    exact_mod_cast hF
  have hFlt : (F n : ℝ) < L ^ ((2 : ℝ) + 1 / (j : ℝ)) := by
    refine lt_of_pow_lt_pow_left₀ j (Real.rpow_nonneg hL0 _) ?_
    rw [pow_eq L hL0 j (by omega)]
    exact hcast
  have hexp0 : (0 : ℝ) ≤ (2 : ℝ) + 1 / (j : ℝ) := by positivity
  calc (F n : ℝ) < L ^ ((2 : ℝ) + 1 / (j : ℝ)) := hFlt
    _ ≤ (Real.log n) ^ ((2 : ℝ) + 1 / (j : ℝ)) := Real.rpow_le_rpow hL0 hLlog hexp0
    _ ≤ (Real.log n) ^ (2 + ε) := Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)

end OMA.B1Erdos368

theorem OMA.solution : OMA.R_Erdos368_erdos_368_upper_bound_R2.H1 := by
  intro h
  exact OMA.B1Erdos368.bridge _ h
