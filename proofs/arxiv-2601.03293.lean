import OMAStatements.S_arxiv_2601_03293

open OMA.S_arxiv_2601_03293 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2601_03293.main) := by
  intro h
  let e : Fin 7 ⊕ Fin 7 ≃ Fin 7 ⊕ Fin 7 :=
    ⟨Sum.elim (.inr <| 2 * ·) (.inl <| 2 * ·), Sum.elim (.inr <| 4 * ·) (.inl <| 4 * ·), by decide, by decide⟩
  have he : ∀ a b, (genPetersen 7 2).Adj (e a) (e b) ↔ (genPetersen 7 3).Adj a b := by
    intro a b; rcases a with a | a <;> rcases b with b | b <;> revert a b <;> unfold genPetersen <;> dsimp [e] <;> decide
  have q : indepPoly (genPetersen 7 3) = indepPoly (genPetersen 7 2) := by
    classical
    unfold indepPoly; simp only [Finset.sum_filter]
    exact Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun S => by
      simp only [Equiv.finsetCongr_apply, Finset.card_map, Finset.mem_map, Equiv.coe_toEmbedding,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, he]
  have ⟨m, hm⟩ := (h 7 3 (by decide) (by decide) (by decide)).1 (q ▸ (h 7 2 (by decide) (by decide) (by decide)).2 ⟨1, rfl⟩)
  omega
