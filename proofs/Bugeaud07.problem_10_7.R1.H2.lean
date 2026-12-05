import OMAReductions.R_Bugeaud07_problem_10_7_R1

-- Step Bugeaud07.problem_10_7.R1.H2: hypothesis H2 of reduction Bugeaud07.problem_10_7.R1
-- Credit: @brunopjacob
-- H2 := 

theorem OMA.solution : OMA.R_Bugeaud07_problem_10_7_R1.H2 := by
  intro h ε hε M
  obtain ⟨α, hα, hP, c, hc⟩ := h ε hε (max M 0)
  have hα0 : 0 < α := lt_of_le_of_lt (le_max_right _ _) hα
  refine ⟨α, lt_of_le_of_lt (le_max_left _ _) hα, hP, c, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hc n hn
  refine ⟨h1, h2.trans ?_⟩
  have he : ε / (2 * α) = ε / α / 2 := by rw [div_div, mul_comm α 2]
  have hpos : 0 ≤ ε / α := (div_pos hε hα0).le
  rw [he]
  linarith
