import OMAReductions.R_oeis_a337546_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_oeis_a337546_R1.H1 := by
  unfold OMA.R_oeis_a337546_R1.H1
  rintro ⟨h1, h, h3⟩
  refine ⟨h1, ?_, h3⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have gen : ∀ x y : ℝ, ((k : ℝ) + 1) * |2 * x - 1 * y| < 2 * y → |x / y - 1 / 2| < ε := by
    intro x y hxy
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hy : 0 < y := by
      have := mul_nonneg hk1.le (abs_nonneg (2 * x - 1 * y))
      linarith
    have e : x / y - 1 / 2 = (2 * x - 1 * y) / (2 * y) := by
      first
        | (field_simp; ring)
        | field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * y), div_lt_iff₀ (by positivity)]
    have h3 : |2 * x - 1 * y| < 1 / ((k : ℝ) + 1) * (2 * y) := by
      rw [one_div_mul_eq_div, lt_div_iff₀ hk1]
      linarith [mul_comm ((k : ℝ) + 1) |2 * x - 1 * y|]
    calc |2 * x - 1 * y| < 1 / ((k : ℝ) + 1) * (2 * y) := h3
      _ < ε * (2 * y) := mul_lt_mul_of_pos_right hk (by positivity)
  obtain ⟨N₀, hN⟩ := h k
  refine ⟨N₀, fun n hn => ?_⟩
  rw [Real.dist_eq]
  apply gen
  have := hN n hn
  exact_mod_cast this
