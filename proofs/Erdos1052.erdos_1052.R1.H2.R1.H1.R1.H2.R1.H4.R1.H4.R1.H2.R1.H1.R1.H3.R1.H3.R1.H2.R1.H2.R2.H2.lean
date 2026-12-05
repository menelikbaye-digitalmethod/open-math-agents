import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R2

-- 271 belongs to each of the four listed sets, so it divides n.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R2.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R2.H2
  intro n h
  obtain ⟨C, hC, hdiv⟩ := h
  rw [List.mem_cons, List.mem_cons, List.mem_cons, List.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl | rfl <;> exact hdiv 271 (by first | decide | simp)
