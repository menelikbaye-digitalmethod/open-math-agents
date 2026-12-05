import OMAReductions.R_Erdos935_erdos_935_parts_iii_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_iii_R2.H1 := by
  intro h2 ℓ hℓ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h2 ℓ hℓ (m + 1)
  refine ⟨N, fun n hn => ?_⟩
  have hR : ((m : ℝ) + 1) * ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) ≤
      (n : ℝ) ^ (ℓ + 1) := by
    exact_mod_cast hN n hn
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hle : ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1) ≤
      1 / ((m : ℝ) + 1) := by
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm1]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt hle hm
