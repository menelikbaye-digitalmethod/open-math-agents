import OMAStatements.S_mo_387066

/-- Translation preserves the range of g. The proposed polynomial raises its infimum. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_387066.main) := by
  intro h
  obtain ⟨g, -, hg⟩ := h (fun x => x ^ 2 + 2)
    (fun _ _ => (analyticAt_id.pow 2).add analyticAt_const)
    (fun x => by nlinarith [sq_nonneg (x-1)])
  have prev (x) := hg (x-1)
  simp only [sub_add_cancel] at prev
  have bounded : BddBelow (Set.range g) :=
    ⟨0, by rintro _ ⟨x,rfl⟩; nlinarith [prev x, sq_nonneg (g (x-1))]⟩
  have up : sInf (Set.range g) + 1 ≤ sInf (Set.range g) := by
    apply le_csInf (Set.range_nonempty g)
    rintro _ ⟨x,rfl⟩
    have := csInf_le bounded (Set.mem_range_self (x-1))
    nlinarith [prev x, sq_nonneg (g (x-1)-1)]
  linarith
