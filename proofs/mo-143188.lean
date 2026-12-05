import OMAStatements.S_mo_143188

theorem OMA.solution : type_of% @OMA.S_mo_143188.main := fun _ _ _ _ _ _ _ _ _ _ _ h ⟨U, o, ⟨e⟩⟩ => h (.of_totallyBounded_nhds ℝ (o.mem_nhds (e fun _ => 1).2) (isCompact_iff_compactSpace.2 e.compactSpace).totallyBounded)
