import OMAStatements.S_mo_303140

theorem OMA.solution : type_of% @OMA.S_mo_303140.main := by
  intro A _ _ _ _ h
  exact ⟨NormedRing.algEquivComplexOfComplete (fun {a} => ⟨fun ha => ha.ne_zero, h a⟩)⟩
