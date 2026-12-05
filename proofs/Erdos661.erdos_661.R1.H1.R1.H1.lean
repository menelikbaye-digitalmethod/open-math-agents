import OMAReductions.R_Erdos661_erdos_661_R1_H1_R1
import Mathlib

-- Step Erdos661.erdos_661.R1.H1.R1.H1: hypothesis H1 of reduction Erdos661.erdos_661.R1.H1.R1
-- Credit: @journeyseeker29-dotcom

/-! Take `k = ⌈1/ε⌉ + 1`, so `1 ≤ ε k`. From `(k d)^2 (L + 1) ≤ n^2` with `L = log₂ n` we get
`k d √(L + 1) ≤ n`, and `log n < (L + 1) log 2 < L + 1` (as `n < 2^(L+1)`), so
`d √(log n) ≤ d √(L + 1) ≤ ε k d √(L + 1) ≤ ε n`. -/

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R1_H1_R1.H1 := by
  intro ε hε
  set K : ℕ := ⌈1 / ε⌉₊ + 1 with hK
  refine ⟨K, by omega, ?_⟩
  intro n d hn h
  set L := Nat.log 2 n with hL
  have hKε : 1 ≤ ε * (K : ℝ) := by
    have h1 := Nat.le_ceil (1 / ε)
    have h2 : (1 / ε) * ε = 1 := by field_simp
    have h3 : ((⌈1 / ε⌉₊ : ℕ) : ℝ) ≤ (K : ℝ) := by rw [hK]; push_cast; linarith
    nlinarith
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
  have hlogle : Real.log n ≤ (L : ℝ) + 1 := by
    have h1 : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : (n : ℝ) < (2 : ℝ) ^ (L + 1) := by exact_mod_cast h1
    have h3 : Real.log n < Real.log ((2 : ℝ) ^ (L + 1)) := Real.log_lt_log (by linarith) h2
    rw [Real.log_pow] at h3
    push_cast at h3
    have h4 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h5 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  have hR : ((K : ℝ) * d) ^ 2 * ((L : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h
  have hs : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hlogpos
  have hsq : Real.sqrt (Real.log n) ≤ Real.sqrt ((L : ℝ) + 1) := Real.sqrt_le_sqrt hlogle
  have hkd : (K : ℝ) * d * Real.sqrt ((L : ℝ) + 1) ≤ n := by
    have := Real.sqrt_le_sqrt hR
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
      Real.sqrt_sq (by positivity)] at this
    exact this
  rw [mul_div_assoc', le_div_iff₀ hs]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hsL : 0 ≤ Real.sqrt ((L : ℝ) + 1) := Real.sqrt_nonneg _
  calc (d : ℝ) * Real.sqrt (Real.log n) ≤ d * Real.sqrt ((L : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hsq hd0
    _ ≤ (ε * K) * (d * Real.sqrt ((L : ℝ) + 1)) := by
        nlinarith [mul_nonneg hd0 hsL]
    _ = ε * ((K : ℝ) * d * Real.sqrt ((L : ℝ) + 1)) := by ring
    _ ≤ ε * n := by nlinarith
