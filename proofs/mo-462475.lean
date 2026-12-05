import OMAStatements.S_mo_462475

theorem OMA.solution : type_of% @OMA.S_mo_462475.main := by
  refine ⟨5, [{0, 1}, {1, 2}, {3, 4}], {1, 3}, {1, 4}, {0, 2, 3}, {0, 2, 4},
    by decide, by decide, by decide, by decide, ?_, by decide, by decide, ?_, ?_,
    ⟨{1, 3}, by decide, by decide⟩, ⟨{1, 3}, by decide, by decide⟩⟩
  · decide
  · decide
  · decide
