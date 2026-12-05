import OMAReductions.R_Erdos82_erdos_82_R2
import Mathlib

/-!
# Proof of `Erdos82.erdos_82.R2.H1`

Bridge: `n < 2^(⌊log₂ n⌋ + 1)` gives `log n < (⌊log₂ n⌋ + 1) log 2 ≤ ⌊log₂ n⌋ + 1`, so
`M (⌊log₂ n⌋ + 1) ≤ F(n)` yields `F(n) / log n ≥ M` for `n ≥ 2`.
-/

open Filter in
theorem OMA.solution : OMA.R_Erdos82_erdos_82_R2.H1 := by
  intro h
  rw [tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := h ⌈b⌉₊
  filter_upwards [eventually_ge_atTop (max N 2)] with n hn
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have h1 := hN n (le_of_max_le_left hn)
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hlt : (n : ℝ) < 2 ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
  have hlog : Real.log n < (Nat.log 2 n + 1 : ℕ) * Real.log 2 := by
    have := Real.log_lt_log (by positivity) hlt
    rwa [Real.log_pow] at this
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Real.log n ≤ (Nat.log 2 n + 1 : ℕ) := by
    have : ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 ≤ (Nat.log 2 n + 1 : ℕ) := by
      have h0 : (0:ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith
  have hF : (⌈b⌉₊ : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (Erdos82.F n : ℝ) := by
    exact_mod_cast h1
  rw [le_div_iff₀ hlogpos]
  have hb : b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
  have hc0 : (0:ℝ) ≤ (⌈b⌉₊ : ℝ) := Nat.cast_nonneg _
  calc b * Real.log n ≤ (⌈b⌉₊ : ℝ) * Real.log n := by
        exact mul_le_mul_of_nonneg_right hb hlogpos.le
    _ ≤ (⌈b⌉₊ : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hL hc0
    _ ≤ _ := hF
