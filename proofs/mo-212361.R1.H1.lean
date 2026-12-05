import OMAReductions.R_mo_212361_R1
import Mathlib

-- Step mo-212361.R1.H1: the bridge from the integer bounds to f(n)/n^4 -> 1/24.

theorem OMA.solution : OMA.R_mo_212361_R1.H1 := by
  unfold OMA.R_mo_212361_R1.H1
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  have hz := hN n hn
  set a : ℕ := OMA.S_mo_212361.fewestCrossings n
  set m : ℝ := (n : ℝ) ^ 4 with hm
  have hr : ((k : ℝ) + 1) * |24 * (a : ℝ) - m| < 24 * m := by
    have := (Int.cast_lt (R := ℝ)).mpr hz
    push_cast at this
    simpa only [one_mul] using this
  have hm0 : (0 : ℝ) < m := by
    have h1 : (0 : ℝ) ≤ ((k : ℝ) + 1) * |24 * (a : ℝ) - m| := by positivity
    linarith
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.dist_eq]
  have he : (a : ℝ) / m - 1 / 24 = (24 * (a : ℝ) - m) / (24 * m) := by
    field_simp
  rw [he, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 24 * m), div_lt_iff₀ (by positivity)]
  have h2 : |24 * (a : ℝ) - m| < 1 / ((k : ℝ) + 1) * (24 * m) := by
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hk1]
    linarith
  calc |24 * (a : ℝ) - m| < 1 / ((k : ℝ) + 1) * (24 * m) := h2
    _ ≤ ε * (24 * m) := by
      apply mul_le_mul_of_nonneg_right hk.le
      positivity
