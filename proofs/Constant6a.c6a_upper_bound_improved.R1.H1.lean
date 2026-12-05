import OMAReductions.R_Constant6a_c6a_upper_bound_improved_R1

theorem OMA.solution : OMA.R_Constant6a_c6a_upper_bound_improved_R1.H1 := by
  refine csSup_le ⟨0, by simp⟩ ?_
  intro c hc
  obtain ⟨i, hi⟩ := hc {∅, {0}} (by decide) (by decide)
  by_cases h : i = 0 <;> simp [Finset.filter_insert, Finset.filter_singleton, h] at hi <;> linarith
