import OMAStatements.S_oeis_a344186

-- The existing witness is checked as a single closed conjunction.
set_option maxRecDepth 25000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a344186.main) := by
  push_neg
  exact ⟨5, 2, 1, by decide +kernel⟩
