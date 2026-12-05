import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R3

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R3.H3.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R3.H2.R3.H3.R3
-- Credit: @josusanmartin
-- A point of W on a line of A cannot lie in B since no point of B lies on such a line.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R3.H3 := by
  classical
  intro W B A hA L hL x hx
  have hx' := Finset.mem_filter.mp hx
  refine Finset.mem_sdiff.mpr ⟨hx'.1, fun hB => hA L hL x hB hx'.2⟩
