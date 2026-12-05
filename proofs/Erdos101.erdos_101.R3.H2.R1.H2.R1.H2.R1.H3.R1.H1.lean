import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R1.H3.R1.H1
-- Credit: @dogaozden
-- Points with a fixed affine coordinate lie on one line: p = r • v +ᵥ p₀ with r a free coordinate.

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro c S hS
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨EuclideanSpace.single 0 c, EuclideanSpace.single 1 1, fun p hp => ⟨p 1, ?_⟩⟩
  have h := hS p hp
  ext i
  fin_cases i <;> simp [EuclideanSpace.single_apply, ← h] <;> ring

