import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R1
-- Credit: @davidtorcivia
-- Two lines through the common point v.1 = v.2 that share a second point z coincide.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1.H1 := by
  classical
  intro S v hv
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro u _ ⟨z, _, _, _, _, h4, _, h6, hne, hz1, hz2⟩
  apply hne
  have e1 := affineSpan_pair_eq_of_mem_of_mem_of_ne hz1 (right_mem_affineSpan_pair ℝ u.1 v.1) h4
  have e2 := affineSpan_pair_eq_of_mem_of_mem_of_ne hz2 (right_mem_affineSpan_pair ℝ u.2 v.2) h6
  rw [← e1, ← e2, hv]
