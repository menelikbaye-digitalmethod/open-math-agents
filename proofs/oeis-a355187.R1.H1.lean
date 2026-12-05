import OMAReductions.R_oeis_a355187_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a355187_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have hR : ((k:ℝ) + 1) * |16 * ((OMA.S_oeis_a355187.a n : ℕ) : ℝ) - 15 * (10:ℝ) ^ n|
      < 16 * (10:ℝ) ^ n := by
    have := (Int.cast_lt (R := ℝ)).mpr h1
    push_cast at this
    exact this
  have hp : (0:ℝ) < 10 ^ n := by positivity
  have hk1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have hk2 : 1 < ε * ((k:ℝ) + 1) := by
    rw [div_lt_iff₀ hk1] at hk
    linarith
  rw [Real.dist_eq]
  have he : ((OMA.S_oeis_a355187.a n : ℕ) : ℝ) / 10 ^ n - 15 / 16
      = (16 * ((OMA.S_oeis_a355187.a n : ℕ) : ℝ) - 15 * 10 ^ n) / (16 * 10 ^ n) := by
    field_simp
  rw [he, abs_div, abs_of_pos (by positivity : (0:ℝ) < 16 * 10 ^ n), div_lt_iff₀ (by positivity)]
  have ha := abs_nonneg (16 * ((OMA.S_oeis_a355187.a n : ℕ) : ℝ) - 15 * (10:ℝ) ^ n)
  nlinarith [mul_le_mul_of_nonneg_left hk2.le ha]
