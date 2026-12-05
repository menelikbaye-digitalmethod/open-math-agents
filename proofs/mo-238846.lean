import OMAStatements.S_mo_238846


open OMA.S_mo_238846

theorem OMA.solution : type_of% @OMA.S_mo_238846.main := by
  intro n k
  constructor
  · rintro ⟨f, hf⟩
    by_cases hn : n = 0
    · simp [hn]
    obtain ⟨h, _⟩ := hf (SimpleGraph.starGraph ⟨0, Nat.pos_of_ne_zero hn⟩)
      (SimpleGraph.isTree_starGraph _)
    simpa using Fintype.card_le_of_injective h h.injective
  · intro hnk
    refine ⟨fun _ y => y, fun T hT => ⟨Fin.castLEEmb hnk, fun x y => ⟨?_, ?_⟩⟩⟩
    · intro m
      cases m
      · exact ⟨x, rfl⟩
      · exact ⟨y, by rw [Function.iterate_succ_apply']⟩
    · exact ⟨1, fun m hm => by cases m <;> simp_all [Function.iterate_succ_apply']⟩
