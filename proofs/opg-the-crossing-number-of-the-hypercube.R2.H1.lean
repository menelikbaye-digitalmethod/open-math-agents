import OMAReductions.R_opg_the_crossing_number_of_the_hypercube_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_opg_the_crossing_number_of_the_hypercube_R2.H1 := by
  unfold OMA.R_opg_the_crossing_number_of_the_hypercube_R2.H1
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have gen : ∀ x y : ℝ, ((k : ℝ) + 1) * |32 * x - 5 * y| < 32 * y → |x / y - 5 / 32| < ε := by
    intro x y hxy
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hy : 0 < y := by
      have := mul_nonneg hk1.le (abs_nonneg (32 * x - 5 * y))
      linarith
    have e : x / y - 5 / 32 = (32 * x - 5 * y) / (32 * y) := by
      first
        | (field_simp; ring)
        | field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 32 * y), div_lt_iff₀ (by positivity)]
    have h3 : |32 * x - 5 * y| < 1 / ((k : ℝ) + 1) * (32 * y) := by
      rw [one_div_mul_eq_div, lt_div_iff₀ hk1]
      linarith [mul_comm ((k : ℝ) + 1) |32 * x - 5 * y|]
    calc |32 * x - 5 * y| < 1 / ((k : ℝ) + 1) * (32 * y) := h3
      _ < ε * (32 * y) := mul_lt_mul_of_pos_right hk (by positivity)
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun d hd => ?_⟩
  rw [Real.dist_eq]
  apply gen
  have := hN d hd
  exact_mod_cast this
