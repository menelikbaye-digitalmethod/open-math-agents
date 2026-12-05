import FormalConjectures.OptimizationConstants.«6a»
theorem OMA.solution : type_of% @Constant6a.c6a_upper_bound := by
  rw [Constant6a.C6a]
  refine csSup_le ⟨0, by simp⟩ ?_
  intro c hc
  obtain ⟨i, hi⟩ := hc {∅, {0}} (by decide) (by decide)
  by_cases h : i = 0 <;> simp [Finset.filter_insert, Finset.filter_singleton, h] at hi <;> linarith
