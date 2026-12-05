import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R3
import Mathlib

-- Step Erdos1013.erdos_1013.parts.ii.R3.H1: hypothesis H1 of reduction Erdos1013.erdos_1013.parts.ii.R3
-- Credit: @muhuuh
-- Given ε > 0 pick k with 1/(k+1) < ε. For j ≥ N the hypothesis forces h(j) > 0 and
-- |h(j+1)/h(j) - 1| = |h(j+1) - h(j)| / h(j) < 1/(k+1) < ε.

theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_parts_ii_R3.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun j hj => ?_⟩
  have hj' := hN j hj
  simp only [one_mul] at hj'
  have habs : (0 : ℤ) ≤ |((Erdos1013.h3 (j + 1) : ℕ) : ℤ) - ((Erdos1013.h3 j : ℕ) : ℤ)| := abs_nonneg _
  have hpos : (0 : ℤ) < ((Erdos1013.h3 j : ℕ) : ℤ) := by nlinarith
  have hposR : (0 : ℝ) < (Erdos1013.h3 j : ℝ) := by exact_mod_cast hpos
  have hR : ((k : ℝ) + 1) * |(Erdos1013.h3 (j + 1) : ℝ) - (Erdos1013.h3 j : ℝ)| < (Erdos1013.h3 j : ℝ) := by
    have := (Int.cast_lt (R := ℝ)).mpr hj'
    push_cast at this
    exact this
  rw [Real.dist_eq]
  have hdiv : (Erdos1013.h3 (j + 1) : ℝ) / (Erdos1013.h3 j : ℝ) - 1 =
      ((Erdos1013.h3 (j + 1) : ℝ) - (Erdos1013.h3 j : ℝ)) / (Erdos1013.h3 j : ℝ) := by
    rw [sub_div, div_self hposR.ne']
  rw [hdiv, abs_div, abs_of_pos hposR, div_lt_iff₀ hposR]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : |(Erdos1013.h3 (j + 1) : ℝ) - (Erdos1013.h3 j : ℝ)| < (Erdos1013.h3 j : ℝ) / ((k : ℝ) + 1) := by
    rw [lt_div_iff₀ hk1]
    linarith
  have h2 : (Erdos1013.h3 j : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) * (Erdos1013.h3 j : ℝ) := by ring
  calc |(Erdos1013.h3 (j + 1) : ℝ) - (Erdos1013.h3 j : ℝ)|
      < 1 / ((k : ℝ) + 1) * (Erdos1013.h3 j : ℝ) := by rw [← h2]; exact h1
    _ ≤ ε * (Erdos1013.h3 j : ℝ) := by
        apply mul_le_mul_of_nonneg_right hk.le hposR.le
