import OMAReductions.R_oeis_a063897_R1

theorem OMA.solution : OMA.R_oeis_a063897_R1.H1 := by
  intro n hn
  refine ⟨65704, fun j hj => ?_⟩
  have hj4 : j ≤ 4 := le_trans hj hn
  interval_cases j <;>
    simp only [OMA.S_oeis_a063897.F] <;> norm_num
