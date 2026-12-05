import OMAStatements.S_mo_267604

open OMA.S_mo_267604

instance (b : Bool) (I : Finset (Fin 8)) : Decidable (extensionIndep b I) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem forbiddenCard (b : Bool) (F : Finset (Fin 8)) (h : F ∈ forbidden b) :
    F.card = 3 := by
  cases b
  · change F ∈ ({{0, 1, 6}, {2, 3, 6}, {4, 5, 6}} : Finset (Finset (Fin 8))) at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> decide
  · change F ∈ ({{0, 1, 7}, {2, 3, 7}} : Finset (Finset (Fin 8))) at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> decide

theorem forbiddenOverlap (b : Bool) (F G : Finset (Fin 8))
    (hF : F ∈ forbidden b) (hG : G ∈ forbidden b) (hne : F ≠ G) :
    (F ∩ G).card ≤ 1 := by
  cases b
  · change F ∈ ({{0, 1, 6}, {2, 3, 6}, {4, 5, 6}} : Finset (Finset (Fin 8))) at hF
    change G ∈ ({{0, 1, 6}, {2, 3, 6}, {4, 5, 6}} : Finset (Finset (Fin 8))) at hG
    simp only [Finset.mem_insert, Finset.mem_singleton] at hF hG
    rcases hF with rfl | rfl | rfl <;> rcases hG with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | decide
  · change F ∈ ({{0, 1, 7}, {2, 3, 7}} : Finset (Finset (Fin 8))) at hF
    change G ∈ ({{0, 1, 7}, {2, 3, 7}} : Finset (Finset (Fin 8))) at hG
    simp only [Finset.mem_insert, Finset.mem_singleton] at hF hG
    rcases hF with rfl | rfl <;> rcases hG with rfl | rfl <;>
      first | exact (hne rfl).elim | decide

theorem extensionSubset (b : Bool) (I J : Finset (Fin 8))
    (hJ : extensionIndep b J) (hIJ : I ⊆ J) : extensionIndep b I := by
  refine ⟨hIJ.trans hJ.1, (Finset.card_le_card hIJ).trans hJ.2.1, ?_⟩
  intro hforbidden
  have hEq := Finset.eq_of_subset_of_card_le hIJ
    ((forbiddenCard b I hforbidden).symm ▸ hJ.2.1)
  exact hJ.2.2 (hEq ▸ hforbidden)

theorem extensionAugment (b : Bool) (I J : Finset (Fin 8))
    (hI : extensionIndep b I) (hJ : extensionIndep b J) (hlt : I.card < J.card) :
    ∃ e ∈ J, e ∉ I ∧ extensionIndep b (insert e I) := by
  have ok (e : Fin 8) (he : e ∈ J) (hne : e ∉ I) :
      insert e I ⊆ ground b ∧ (insert e I).card ≤ 3 := by
    refine ⟨Finset.insert_subset_iff.mpr ⟨hJ.1 he, hI.1⟩, ?_⟩
    rw [Finset.card_insert_of_notMem hne]
    exact hlt.trans_le hJ.2.1
  obtain ⟨e, he, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  by_cases hbad : insert e I ∈ forbidden b
  · have hnot : ¬ J ⊆ insert e I := by
      intro h
      have hEq : J = insert e I :=
        Finset.eq_of_subset_of_card_le h (by rwa [Finset.card_insert_of_notMem hne])
      exact hJ.2.2 (hEq.symm ▸ hbad)
    obtain ⟨f, hf, hnf⟩ := Finset.not_subset.mp hnot
    have hnfI : f ∉ I := fun h => hnf (Finset.mem_insert_of_mem h)
    have hdistinct : insert e I ≠ insert f I := by
      intro hEq
      exact hnf (hEq.symm ▸ Finset.mem_insert_self f I)
    refine ⟨f, hf, hnfI, (ok f hf hnfI).1, (ok f hf hnfI).2, ?_⟩
    intro hfBad
    have hcard := forbiddenCard b _ hbad
    rw [Finset.card_insert_of_notMem hne] at hcard
    have hsub := Finset.card_le_card
      (Finset.subset_inter (Finset.subset_insert e I) (Finset.subset_insert f I))
    have hover := forbiddenOverlap b _ _ hbad hfBad hdistinct
    omega
  · exact ⟨e, he, hne, (ok e he hne).1, (ok e he hne).2, hbad⟩

noncomputable def matroidExtension (side : Bool) : IndepMatroid (Fin 8) :=
  IndepMatroid.ofFinset (ground side : Set (Fin 8)) (extensionIndep side)
    (by cases side <;> decide) (fun {I J} => extensionSubset side I J)
    (fun {I J} => extensionAugment side I J)
    (fun {I} h => Finset.coe_subset.mpr h.1)

theorem extensionIndep_iff (b : Bool) (I : Finset (Fin 8)) :
    (matroidExtension b).matroid.Indep I ↔ extensionIndep b I := by
  rw [IndepMatroid.matroid_indep_iff]
  unfold matroidExtension
  apply IndepMatroid.ofFinset_indep

theorem ruledOutTriple (P : Matroid (Fin 8)) (a b : Fin 8)
    (hab : a ≠ b) (I : Finset (Fin 8)) (hI : I.card = 3)
    (hS : I ⊆ {a, b, 6, 7}) (hpair : P.Indep ↑({a, b} : Finset (Fin 8)))
    (hl : ¬ P.Indep ↑({6, a, b} : Finset (Fin 8)))
    (hr : ¬ P.Indep ↑({7, a, b} : Finset (Fin 8))) : ¬ P.Indep ↑I := by
  intro hi
  obtain ⟨e, he, hnot, heI⟩ := hpair.augment_finset hi (by simp [hab, hI])
  have he' := hS he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he' hnot
  rcases he' with rfl | rfl | rfl | rfl
  · exact hnot (Or.inl rfl)
  · exact hnot (Or.inr rfl)
  · exact hl (by simpa only [Finset.coe_insert] using heI)
  · exact hr (by simpa only [Finset.coe_insert] using heI)

theorem OMA.solution : type_of% @OMA.S_mo_267604.main := by
  refine ⟨(matroidExtension false).matroid, (matroidExtension true).matroid,
    rfl, rfl, extensionIndep_iff false, extensionIndep_iff true, ?_⟩
  rintro ⟨P, hL, hR⟩
  have liftL (I : Finset (Fin 8)) (hi : extensionIndep false I) : P.Indep ↑I := by
    have h := (extensionIndep_iff false I).2 hi
    rw [← hL, Matroid.restrict_indep_iff] at h
    exact h.1
  have liftR (I : Finset (Fin 8)) (hi : extensionIndep true I) : P.Indep ↑I := by
    have h := (extensionIndep_iff true I).2 hi
    rw [← hR, Matroid.restrict_indep_iff] at h
    exact h.1
  have lowerL (I : Finset (Fin 8)) (hs : I ⊆ ground false)
      (hi : ¬ extensionIndep false I) : ¬ P.Indep ↑I := by
    intro h
    apply hi
    apply (extensionIndep_iff false I).1
    rw [← hL, Matroid.restrict_indep_iff]
    exact ⟨h, Finset.coe_subset.mpr hs⟩
  have lowerR (I : Finset (Fin 8)) (hs : I ⊆ ground true)
      (hi : ¬ extensionIndep true I) : ¬ P.Indep ↑I := by
    intro h
    apply hi
    apply (extensionIndep_iff true I).1
    rw [← hR, Matroid.restrict_indep_iff]
    exact ⟨h, Finset.coe_subset.mpr hs⟩
  have first (I : Finset (Fin 8)) (hc : I.card = 3) (hs : I ⊆ {0, 1, 6, 7}) :
      ¬ P.Indep ↑I :=
    ruledOutTriple P 0 1 (by decide) I hc hs
      (liftL {0, 1} (by decide)) (lowerL {6, 0, 1} (by decide) (by decide))
      (lowerR {7, 0, 1} (by decide) (by decide))
  have second (I : Finset (Fin 8)) (hc : I.card = 3) (hs : I ⊆ {2, 3, 6, 7}) :
      ¬ P.Indep ↑I :=
    ruledOutTriple P 2 3 (by decide) I hc hs
      (liftL {2, 3} (by decide)) (lowerL {6, 2, 3} (by decide) (by decide))
      (lowerR {7, 2, 3} (by decide) (by decide))
  have hxy : ¬ P.Indep ↑({6, 7} : Finset (Fin 8)) := by
    intro h
    obtain ⟨e, he, _, heI⟩ := h.augment_finset (liftL {0, 1, 2} (by decide)) (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact first {0, 6, 7} (by decide) (by decide) (by simpa only [Finset.coe_insert] using heI)
    · exact first {1, 6, 7} (by decide) (by decide) (by simpa only [Finset.coe_insert] using heI)
    · exact second {2, 6, 7} (by decide) (by decide) (by simpa only [Finset.coe_insert] using heI)
  obtain ⟨e, he, hnot, heI⟩ :=
    (liftL {6, 4} (by decide)).augment_finset (liftR {7, 4, 5} (by decide)) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact hxy (heI.subset (by
      simpa only [← Finset.coe_insert] using
        (Finset.coe_subset.mpr (by decide : ({6, 7} : Finset (Fin 8)) ⊆ {7, 6, 4}))))
  · exact hnot (by simp)
  · exact lowerL {5, 6, 4} (by decide) (by decide) (by simpa only [Finset.coe_insert] using heI)
