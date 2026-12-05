import OMAStatements.S_oeis_a085096

open OMA.S_oeis_a085096 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a085096.main) := by
  intro h
  unfold IsPal at h
  obtain ⟨j,l,u,e⟩ := h.2 1230 (by simp) (by decide)
  interval_cases j <;> revert e <;> decide
