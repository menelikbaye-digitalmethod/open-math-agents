import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R3

-- Step Erdos101.erdos_101.R1.H2.R3.H2.R3.H4.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R3.H2.R3.H4.R3
-- linesWithPointsFor 4 S consists of lines L with (L ∩ S).ncard = 4; rewrite that set as the Finset filter.

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R3.H1 := by
  intro S _ A hA L hL
  obtain ⟨_, hcard⟩ := hA L hL
  have : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext x; simp [and_comm]
  rw [← hcard, ← this, Set.ncard_coe_finset]
