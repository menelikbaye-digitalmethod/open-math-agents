import OMAStatements.S_oeis_a304321

open OMA.S_oeis_a304321 in
theorem OMA.solution : type_of% @OMA.S_oeis_a304321.main := by
  have h : ∀ x ∈ rowTable, 0 < x := by decide
  intro n
  unfold a List.getD Option.getD
  split
  · exact h _ (List.mem_of_getElem? ‹_›)
  · decide
