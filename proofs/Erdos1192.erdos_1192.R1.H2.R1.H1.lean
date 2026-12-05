import OMAReductions.R_Erdos1192_erdos_1192_R1_H2_R1
import Mathlib

/-!
# Erdos1192.erdos_1192.R1.H2.R1.H1: dyadic prefix bounds interpolate

For x ≥ 2^J let j = Nat.log 2 x + 1: then j ≥ J, x < 2^j ≤ 2x, and the prefix sum up to x is at
most the one up to 2^j, which is at most C 2^j ≤ 2 C x.
-/

open Filter Finset Asymptotics

theorem OMA.solution : OMA.R_Erdos1192_erdos_1192_R1_H2_R1.H1 := by
  intro a C J h
  refine IsBigO.of_bound (2 * C : ℕ) ?_
  filter_upwards [eventually_ge_atTop (2 ^ J)] with x hx
  have hx0 : x ≠ 0 := by
    have : 1 ≤ 2 ^ J := Nat.one_le_two_pow
    omega
  set j := Nat.log 2 x + 1 with hj
  have hJ : J ≤ j := by
    have := Nat.le_log_of_pow_le (by norm_num) hx
    omega
  have hxj : x < 2 ^ j := Nat.lt_pow_succ_log_self (by norm_num) x
  have hjx : 2 ^ j ≤ 2 * x := by
    rw [hj, pow_succ]
    have := Nat.pow_log_le_self 2 hx0
    omega
  have hsub : ∑ n ∈ range (x + 1), a n ≤ ∑ n ∈ range (2 ^ j + 1), a n :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
  have hN : ∑ n ∈ range (x + 1), a n ≤ 2 * C * x := by
    have := h j hJ
    calc ∑ n ∈ range (x + 1), a n ≤ ∑ n ∈ range (2 ^ j + 1), a n := hsub
      _ ≤ C * 2 ^ j := this
      _ ≤ C * (2 * x) := Nat.mul_le_mul_left C hjx
      _ = 2 * C * x := by ring
  have e : (∑ n ∈ range (x + 1), (a n : ℝ)) = ((∑ n ∈ range (x + 1), a n : ℕ) : ℝ) := by
    push_cast; rfl
  rw [e, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hN
