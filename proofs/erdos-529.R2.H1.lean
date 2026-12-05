import OMAReductions.R_erdos_529_R2
import Mathlib

-- Step erdos-529.R2.H1: hypothesis H1 of reduction erdos-529.R2
-- Credit: @muhuuh
-- d_k(n) ≥ 0 (mean of distances). (i) With M = (|b|+1)², M·n ≤ d₂(n)² gives (|b|+1)√n ≤ d₂(n), so
-- d₂(n)/√n ≥ b eventually. (ii) d_k(n)² ≤ C·n gives d_k(n) = √(d_k(n)²) ≤ √(max C 0)·√n.

open Filter Asymptotics OMA.S_erdos_529

theorem OMA.solution : OMA.R_erdos_529_R2.H1 := by
  rintro ⟨hd2, hdk⟩
  have hd0 : ∀ k n, 0 ≤ d k n := by
    intro k n
    unfold OMA.S_erdos_529.d OMA.S_erdos_529.dist0
    positivity
  constructor
  · refine Filter.tendsto_atTop.mpr (fun b => ?_)
    filter_upwards [hd2 ((|b| + 1) ^ 2), eventually_ge_atTop 1] with n hn hn1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
    have hsq : ((|b| + 1) * Real.sqrt n) ^ 2 = (|b| + 1) ^ 2 * n := by
      rw [mul_pow, Real.sq_sqrt hnpos.le]
    have hle : ((|b| + 1) * Real.sqrt n) ^ 2 ≤ (d 2 n) ^ 2 := by
      rw [hsq]
      exact hn
    have h1 : (|b| + 1) * Real.sqrt n ≤ d 2 n :=
      le_of_pow_le_pow_left₀ two_ne_zero (hd0 2 n) hle
    rw [le_div_iff₀ hs]
    have h2 : b * Real.sqrt n ≤ (|b| + 1) * Real.sqrt n :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self b]) hs.le
    linarith
  · intro k hk
    obtain ⟨C, hC⟩ := hdk k hk
    refine Asymptotics.IsBigO.of_bound (Real.sqrt (max C 0)) ?_
    filter_upwards [hC] with n hn
    rw [Real.norm_of_nonneg (hd0 k n), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hmax : (d k n) ^ 2 ≤ max C 0 * n := by
      nlinarith [le_max_left C 0]
    calc d k n = Real.sqrt ((d k n) ^ 2) := (Real.sqrt_sq (hd0 k n)).symm
      _ ≤ Real.sqrt (max C 0 * n) := Real.sqrt_le_sqrt hmax
      _ = Real.sqrt (max C 0) * Real.sqrt n := Real.sqrt_mul (le_max_right C 0) _
