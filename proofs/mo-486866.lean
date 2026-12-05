import OMAStatements.S_mo_486866

theorem OMA.solution : type_of% @OMA.S_mo_486866.main := by
  refine ⟨id, not, ?_, ?_⟩
  · refine ⟨⟨fun p => (p.2, xor p.1 p.2), fun q => (xor q.1 q.2, q.1), ?_, ?_⟩, ?_⟩
    · intro p; cases p with | mk a b => cases a <;> cases b <;> rfl
    · intro q; cases q with | mk a b => cases a <;> cases b <;> rfl
    · intro p; cases p with | mk a b => cases a <;> cases b <;> rfl
  · rintro ⟨e, he⟩
    have := he true
    cases h : e true <;> simp_all
