import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R5_H1_R1_H2_R1

/-- Distribute the product and use linearity of the finite average. -/
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R5_H1_R1_H2_R1.H1 := by
  intro M F G b t
  simp_rw [sub_mul]
  rw [Finset.expect_sub_distrib, ← Finset.mul_expect, le_sub_iff_add_le]
