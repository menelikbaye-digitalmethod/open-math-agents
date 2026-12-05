import OMAStatements.S_arxiv_2210_14042

open OMA.S_arxiv_2210_14042

/-- Sort the chains of a transitive forward relation by their maximum length
ending at each vertex. Any comparable pair gets different ranks. -/
private theorem chainRanks {n b : ℕ} (r : Fin n → Fin n → Prop)
    (forward : ∀ ⦃i j⦄, r i j → i < j)
    (trans : ∀ ⦃i j k⦄, r i j → r j k → r i k)
    (bounded : ¬ HasPattern (b + 1) r) :
    ∃ rank : Fin n → Fin b, ∀ ⦃i j⦄, r i j → rank i < rank j := by
  classical
  let valid (i : Fin n) (t : Finset (Fin n)) : Prop :=
    (∀ x ∈ t, x = i ∨ r x i) ∧ (∀ x ∈ t, ∀ y ∈ t, x < y → r x y)
  have maximal (i : Fin n) :
      ∃ t, valid i t ∧ 0 < t.card ∧ ∀ u, valid i u → u.card ≤ t.card := by
    let choices := (Finset.univ : Finset (Finset (Fin n))).filter (valid i)
    have singleton : ({i} : Finset (Fin n)) ∈ choices := by
      simp [choices, valid]
    obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image choices Finset.card ⟨{i}, singleton⟩
    have hone := hmax {i} singleton
    simp only [Finset.card_singleton] at hone
    exact ⟨t, (Finset.mem_filter.mp ht).2, by omega,
      fun u hu => hmax u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)⟩
  choose t ht hpos hmax using maximal
  have hbound (i : Fin n) : (t i).card ≤ b := by
    by_contra! h
    exact bounded ⟨t i, by omega, (ht i).2⟩
  let rank (i : Fin n) : Fin b := ⟨(t i).card - 1, by have := hpos i; have := hbound i; omega⟩
  refine ⟨rank, ?_⟩
  intro i j hij
  have allRelated : ∀ x ∈ t i, r x j := by
    intro x hx
    rcases (ht i).1 x hx with rfl | hxi
    · exact hij
    · exact trans hxi hij
  have fresh : j ∉ t i := fun h => (lt_irrefl j) (forward (allRelated j h))
  have extension : valid j (insert j (t i)) := by
    constructor
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (allRelated x hx)
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with heq | hx'
      · subst x
        rcases Finset.mem_insert.mp hy with heq | hy'
        · subst y
          exact (lt_irrefl _ hxy).elim
        · exact (lt_asymm hxy (forward (allRelated y hy'))).elim
      · rcases Finset.mem_insert.mp hy with heq | hy'
        · subst y
          exact allRelated x hx'
        · exact (ht i).2 x hx' y hy' hxy
  have enlarged := hmax j _ extension
  rw [Finset.card_insert_of_notMem fresh] at enlarged
  change (t i).card - 1 < (t j).card - 1
  have hiPos := hpos i
  have hjPos := hpos j
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14042.main := by
  intro ℓ s w _ _ _ left right hleft hright hend hdisjoint
  classical
  by_contra! noPattern
  obtain ⟨noLine, noStack, noWave⟩ := noPattern
  obtain ⟨lineRank, hLine⟩ := chainRanks (fun i j => right i < left j)
    (by intro i j h; exact hleft.lt_iff_lt.mp ((hend i).trans h))
    (by intro i j k h₁ h₂; exact h₁.trans ((hend j).trans h₂)) noLine
  obtain ⟨stackRank, hStack⟩ := chainRanks (fun i j => i < j ∧ right j < right i)
    (by intro i j h; exact h.1)
    (by intro i j k h₁ h₂; exact ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩) (by
      rintro ⟨t, ht, h⟩
      exact noStack ⟨t, ht, fun i hi j hj hij => (h i hi j hj hij).2⟩)
  let color i := (lineRank i, stackRank i)
  obtain ⟨c, -, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Finset.univ) (t := Finset.univ) (f := color) (n := w)
    (fun _ _ => Finset.mem_univ _) (by simp)
  apply noWave
  refine ⟨Finset.univ.filter (fun i => color i = c), by omega, ?_⟩
  intro i hi j hj hij
  have same := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
  have sameLine : lineRank i = lineRank j := congrArg Prod.fst same
  have sameStack : stackRank i = stackRank j := congrArg Prod.snd same
  constructor
  · apply lt_of_le_of_ne _ (hdisjoint j i)
    exact le_of_not_gt (fun h => (ne_of_lt (hLine h)) sameLine)
  · apply lt_of_le_of_ne _ (fun h => (ne_of_lt hij) (hright h))
    exact le_of_not_gt (fun h => (ne_of_lt (hStack ⟨hij, h⟩)) sameStack)
