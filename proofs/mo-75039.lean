import OMAStatements.S_mo_75039

theorem OMA.solution : type_of% @OMA.S_mo_75039.main := by
  refine ⟨?_, 4, 5, by norm_num⟩
  intro i k h1 h2 h3 h4 h
  interval_cases i <;> interval_cases k <;> omega
