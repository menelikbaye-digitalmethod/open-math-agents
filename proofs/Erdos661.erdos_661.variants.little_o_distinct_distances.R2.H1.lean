import OMAReductions.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R2
import Mathlib

open Filter EuclideanGeometry

theorem OMA.solution :
    OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R2.H1 := by
  intro h2
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc
  obtain ⟨N, hN⟩ := h2 (m + 1)
  rw [eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hR : ((m : ℝ) + 1) * (Erdos661.minimalCrossDistances ℝ² n : ℝ) ≤
      (minimalDistinctDistances ℝ² (2 * n) : ℝ) := by exact_mod_cast h
  have hd0 : (0 : ℝ) ≤ (minimalDistinctDistances ℝ² (2 * n) : ℝ) := Nat.cast_nonneg _
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  calc (Erdos661.minimalCrossDistances ℝ² n : ℝ)
        = (1 / ((m : ℝ) + 1)) * (((m : ℝ) + 1) * (Erdos661.minimalCrossDistances ℝ² n : ℝ)) := by
          rw [← mul_assoc, one_div_mul_cancel hm1.ne', one_mul]
    _ ≤ (1 / ((m : ℝ) + 1)) * (minimalDistinctDistances ℝ² (2 * n) : ℝ) :=
          mul_le_mul_of_nonneg_left hR (by positivity)
    _ ≤ c * (minimalDistinctDistances ℝ² (2 * n) : ℝ) :=
          mul_le_mul_of_nonneg_right hm.le hd0
