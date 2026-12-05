import OMAReductions.R_oeis_a005432_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_oeis_a005432_R2.H1 := by
  intro h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h2 j
  refine ⟨max N 1, fun n hn => ?_⟩
  obtain ⟨hlo, hhi⟩ := hN n (le_of_max_le_left hn)
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have ha : 0 < OMA.S_oeis_a005432.a n := by
    rcases Nat.eq_zero_or_pos (OMA.S_oeis_a005432.a n) with h0 | h0
    · exfalso
      rw [h0, zero_pow (by positivity : 16 * (j + 1) ≠ 0)] at hlo
      have : 0 < 2 ^ (n ^ 2 * j) := by positivity
      omega
    · exact h0
  have haR : (0 : ℝ) < (OMA.S_oeis_a005432.a n : ℝ) := by exact_mod_cast ha
  have e1 : (2 : ℝ) ^ (n ^ 2 * j) ≤ (OMA.S_oeis_a005432.a n : ℝ) ^ (16 * (j + 1)) := by
    exact_mod_cast hlo
  have e2 : (OMA.S_oeis_a005432.a n : ℝ) ^ (16 * (j + 1)) ≤ (2 : ℝ) ^ (n ^ 2 * (j + 2)) := by
    exact_mod_cast hhi
  have l1 := Real.log_le_log (by positivity) e1
  have l2 := Real.log_le_log (pow_pos haR _) e2
  rw [Real.log_pow, Real.log_pow] at l1 l2
  push_cast at l1 l2
  have hQ : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    positivity
  set Q : ℝ := (n : ℝ) ^ 2 with hQdef
  set t : ℝ := Real.log (OMA.S_oeis_a005432.a n : ℝ) / Q with htdef
  have hth : Real.log (OMA.S_oeis_a005432.a n : ℝ) = t * Q := (div_mul_cancel₀ _ hQ.ne').symm
  rw [hth] at l1 l2
  have hA0 : (16 * ((j : ℝ) + 1) * t) * Q ≤ (((j : ℝ) + 2) * Real.log 2) * Q := by linarith
  have hB0 : ((j : ℝ) * Real.log 2) * Q ≤ (16 * ((j : ℝ) + 1) * t) * Q := by linarith
  have hA := le_of_mul_le_mul_right hA0 hQ
  have hB := le_of_mul_le_mul_right hB0 hQ
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hl2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hj' : 1 < ε * ((j : ℝ) + 1) := by
    rw [div_lt_iff₀ (by positivity)] at hj
    linarith
  have hpos : (0 : ℝ) ≤ 16 * ((j : ℝ) + 1) := by positivity
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor
  · by_contra hc
    push_neg at hc
    have := mul_le_mul_of_nonneg_right hc hpos
    nlinarith
  · by_contra hc
    push_neg at hc
    have := mul_le_mul_of_nonneg_right hc hpos
    nlinarith
