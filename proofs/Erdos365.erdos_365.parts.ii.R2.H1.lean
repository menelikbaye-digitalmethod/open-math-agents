import OMAReductions.R_Erdos365_erdos_365_parts_ii_R2
import Mathlib

-- Step Erdos365.erdos_365.parts.ii.R2.H1: hypothesis H1 of reduction Erdos365.erdos_365.parts.ii.R2
-- Credit: @muhuuh
-- For x ≥ 3: ⌊log₂ x⌋ + 1 ≤ 2 log x + 1 ≤ 3 log x, so P(x) ≤ C (3 log x)^k ≤ (C·3^k + 1)(log x)^k.

open Filter

namespace OMA.B1Erdos365

theorem log_three_gt_one : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  norm_num at this
  linarith

theorem natLog_le (x : ℕ) (hx : x ≠ 0) : ((Nat.log 2 x : ℕ) : ℝ) ≤ 2 * Real.log x := by
  have h1 : ((2 : ℝ) ^ (Nat.log 2 x)) ≤ (x : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hx
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have h4 : (0 : ℝ) ≤ ((Nat.log 2 x : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem bridge (f : ℕ → ℕ) (h : ∃ C k N : ℕ, ∀ x ≥ N, f x ≤ C * (Nat.log 2 x + 1) ^ k) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ x : ℕ in atTop, (f x : ℝ) ≤ C * (Real.log x) ^ k := by
  obtain ⟨C, k, N, hC⟩ := h
  refine ⟨(C : ℝ) * 3 ^ k + 1, by positivity, k, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 3)] with x hx
  have hxN : N ≤ x := le_of_max_le_left hx
  have hx3 : 3 ≤ x := le_of_max_le_right hx
  have h1' : (f x : ℝ) ≤ (C : ℝ) * (((Nat.log 2 x : ℕ) : ℝ) + 1) ^ k := by
    exact_mod_cast hC x hxN
  have hlog1 : 1 ≤ Real.log x := by
    have h3 : Real.log 3 ≤ Real.log x :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hx3)
    linarith [log_three_gt_one]
  have hL : ((Nat.log 2 x : ℕ) : ℝ) ≤ 2 * Real.log x := natLog_le x (by omega)
  have hL3 : ((Nat.log 2 x : ℕ) : ℝ) + 1 ≤ 3 * Real.log x := by linarith
  have hL0 : (0 : ℝ) ≤ ((Nat.log 2 x : ℕ) : ℝ) + 1 := by positivity
  have hpow : (((Nat.log 2 x : ℕ) : ℝ) + 1) ^ k ≤ (3 * Real.log x) ^ k :=
    pow_le_pow_left₀ hL0 hL3 k
  rw [mul_pow] at hpow
  have hlk : 0 ≤ Real.log x ^ k := pow_nonneg (by linarith) k
  have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  calc (f x : ℝ) ≤ (C : ℝ) * (((Nat.log 2 x : ℕ) : ℝ) + 1) ^ k := h1'
    _ ≤ (C : ℝ) * (3 ^ k * Real.log x ^ k) := mul_le_mul_of_nonneg_left hpow hC0
    _ ≤ ((C : ℝ) * 3 ^ k + 1) * Real.log x ^ k := by nlinarith

end OMA.B1Erdos365

theorem OMA.solution : OMA.R_Erdos365_erdos_365_parts_ii_R2.H1 := by
  intro h
  exact OMA.B1Erdos365.bridge _ h
