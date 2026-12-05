import OMAStatements.S_mo_382834
open OMA.S_mo_382834 Finset
private theorem empty_traps {d} (s t : P d) :
    traps s t = ∅ ↔ ∀ i, reaches s t i := by
  classical
  constructor
  · intro hn
    let A := univ.filter (reaches s t)
    have memA (i) : i ∈ A ↔ reaches s t i := by simp [A]
    have h0 : 0 ∈ A := (memA _).mpr .refl
    by_contra! h
    obtain ⟨i,hi⟩ := h
    have hne : A ≠ univ := by
      intro he
      exact hi ((memA i).mp (he ▸ mem_univ i))
    have ht : A ∈ traps s t := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,h0,hne,?_⟩
      intro j hj
      exact ⟨(memA _).mpr (((memA _).mp hj).tail (Or.inl rfl)),
        (memA _).mpr (((memA _).mp hj).tail (Or.inr rfl))⟩
    simpa [hn] using ht
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    intro A hA
    obtain ⟨_,h0,hne,hcl⟩ := mem_filter.mp hA
    apply hne
    apply eq_univ_of_forall
    intro i
    have hi := h i
    unfold reaches at hi
    induction hi with
    | refl => exact h0
    | tail _ hm ih =>
      rcases hm with hs | ht
      · exact hs ▸ (hcl _ ih).1
      · exact ht ▸ (hcl _ ih).2

theorem OMA.solution : type_of% @OMA.S_mo_382834.main := by
  classical
  intro d a b c
  rw [card_filter]
  push_cast
  apply sum_congr rfl
  intro u _
  rw [sum_powerset_neg_one_pow_card]
  simp [empty_traps]
