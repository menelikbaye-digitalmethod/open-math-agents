import OMAReductions.R_oeis_a083214_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_oeis_a083214_R1.H1 := by
  unfold OMA.R_oeis_a083214_R1.H1
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc
  obtain ⟨N, hN⟩ := h (m + 1) (Nat.succ_pos m)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  obtain ⟨h1, h2⟩ := hN n hn
  have h1' : ((m : ℝ) + 1) * (OMA.S_oeis_a083214.a n : ℝ) ≤ (3 * ((m : ℝ) + 1) + 1) * (n : ℝ) := by
    exact_mod_cast h1
  have h2' : 3 * ((m : ℝ) + 1) * (n : ℝ) ≤ ((m : ℝ) + 1) * (OMA.S_oeis_a083214.a n : ℝ) + (n : ℝ) := by
    exact_mod_cast h2
  rw [Real.norm_eq_abs, Real.norm_natCast]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hab : |(OMA.S_oeis_a083214.a n : ℝ) - 3 * n| ≤ (n : ℝ) / ((m : ℝ) + 1) := by
    rw [abs_le]
    constructor
    · have hh : -((n : ℝ) / ((m : ℝ) + 1)) * ((m : ℝ) + 1) ≤
          ((OMA.S_oeis_a083214.a n : ℝ) - 3 * n) * ((m : ℝ) + 1) := by
        rw [neg_mul, div_mul_cancel₀ _ hm1.ne']
        nlinarith
      exact le_of_mul_le_mul_right hh hm1
    · have hh : ((OMA.S_oeis_a083214.a n : ℝ) - 3 * n) * ((m : ℝ) + 1) ≤
          ((n : ℝ) / ((m : ℝ) + 1)) * ((m : ℝ) + 1) := by
        rw [div_mul_cancel₀ _ hm1.ne']
        nlinarith
      exact le_of_mul_le_mul_right hh hm1
  calc |(OMA.S_oeis_a083214.a n : ℝ) - 3 * n| ≤ (n : ℝ) / ((m : ℝ) + 1) := hab
    _ = 1 / ((m : ℝ) + 1) * (n : ℝ) := by ring
    _ ≤ c * (n : ℝ) := mul_le_mul_of_nonneg_right hm.le hn0
