import OMAReductions.R_PartitionParity_parkin_shanks_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_PartitionParity_parkin_shanks_R2.H1 := by
  unfold OMA.R_PartitionParity_parkin_shanks_R2.H1
  rintro ⟨hE, hO⟩
  refine ⟨?_, ?_⟩
  · have h := hE
    unfold Set.HasDensity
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
    obtain ⟨N, hN⟩ := h k
    refine ⟨N, fun b hb => ?_⟩
    rw [Real.dist_eq]
    have hI : (Set.Iio b).ncard = b := by
      rw [← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, hI]
    apply gen
    have := hN b hb
    exact_mod_cast this

  · have h := hO
    unfold Set.HasDensity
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
    obtain ⟨N, hN⟩ := h k
    refine ⟨N, fun b hb => ?_⟩
    rw [Real.dist_eq]
    have hI : (Set.Iio b).ncard = b := by
      rw [← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, hI]
    apply gen
    have := hN b hb
    exact_mod_cast this

