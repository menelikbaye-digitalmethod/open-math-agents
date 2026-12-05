import OMAStatements.S_mo_121037

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_121037.main := by
  intro n hn
  ext x
  simp only [Finset.mem_sub, Finset.mem_Icc]
  constructor
  · rintro ⟨a, ⟨ha, hb⟩, b, ⟨hc, hd⟩, rfl⟩
    omega
  · intro hx
    by_cases h : 0 ≤ x
    · refine ⟨x + 1, ?_, 1, ?_, by omega⟩ <;> omega
    · refine ⟨1, ?_, 1 - x, ?_, by omega⟩ <;> omega