import OMAStatements.S_mo_223548

open OMA.S_mo_223548 in
theorem OMA.solution : type_of% @OMA.S_mo_223548.main := by
  classical
  intro m V _
  refine ⟨fun v => (v.1 : ℕ), ?_, ?_⟩
  · intro u v h
    have h' : u.1 ≠ v.1 := h
    exact fun e => h' (Fin.ext e)
  · intro κ' hκ' k T hT
    let f : ℕ → ℕ := fun t =>
      if h : ∃ w : ((i : Fin m) × V i), κ' w = t then ((Classical.choose h).1 : ℕ) else 0
    refine ⟨T.image f, (Finset.card_image_le).trans hT, ?_⟩
    apply Finset.card_le_card
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [Finset.mem_image]
    refine ⟨κ' v, hv, ?_⟩
    have hex : ∃ w : ((i : Fin m) × V i), κ' w = κ' v := ⟨v, rfl⟩
    show (if h : ∃ w : ((i : Fin m) × V i), κ' w = κ' v then ((Classical.choose h).1 : ℕ) else 0)
      = (v.1 : ℕ)
    rw [dif_pos hex]
    have hs := Classical.choose_spec hex
    by_contra hne
    have hadj : (SimpleGraph.completeMultipartiteGraph V).Adj (Classical.choose hex) v := by
      show (Classical.choose hex).1 ≠ v.1
      intro e; exact hne (by rw [e])
    exact hκ' _ _ hadj hs
