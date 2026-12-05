import OMAStatements.S_mo_19905

theorem OMA.solution : type_of% @OMA.S_mo_19905.main := by
  intro p hp hsum c r
  constructor
  · rintro ⟨g, b, ⟨hg, hb, _, hobs⟩, rfl⟩
    refine ⟨by linarith [hobs c], fun i => ?_⟩
    linarith [hb i, hobs i, hobs c]
  · rintro ⟨hu, hl⟩
    refine ⟨4 * (p c - r), fun i => p i - (p c - r),
      ⟨by linarith, fun i => by linarith [hl i], ?_, fun i => by ring⟩, by ring⟩
    rw [Finset.sum_sub_distrib, hsum]
    simp <;> ring
