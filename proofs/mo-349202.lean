import OMAStatements.S_mo_349202

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_349202.main := by
  intro C _
  refine ⟨?_, ?_, ?_⟩
  · intro J
    constructor
    · intro h
      let Ω : Sheaf J (Type _) :=
        ⟨(Functor.closedSieves J).toFunctor,
          (isSheaf_iff_isSheaf_of_type J _).2 (classifier_isSheaf J)⟩
      obtain ⟨hΩ⟩ := h Ω
      have hUnit : IsTerminal (PUnit : Type _) := Types.isTerminalPUnit
      have e := (sheafToPresheaf J _).mapIso
        (hΩ.uniqueUpToIso (Sheaf.isTerminalTerminal J hUnit))
      have hTop : Presheaf.IsSheaf (⊤ : GrothendieckTopology C) Ω.obj :=
        (Presheaf.isSheaf_of_iso_iff (J := ⊤) e).2 (Presheaf.isSheaf_of_isTerminal ⊤ hUnit)
      exact top_unique (le_topology_of_closedSieves_isSheaf
        ((isSheaf_iff_isSheaf_of_type ⊤ _).1 hTop))
    · intro h F
      exact ⟨F.isTerminalOfEqTop h⟩
  · intro J K h
    refine ⟨fun _ hP => hP.of_le h.le, (Functor.closedSieves J).toFunctor, ?_, ?_⟩
    · exact (isSheaf_iff_isSheaf_of_type J _).2 (classifier_isSheaf J)
    · intro hP
      exact h.not_ge (le_topology_of_closedSieves_isSheaf
        ((isSheaf_iff_isSheaf_of_type K _).1 hP))
  · intro J
    constructor
    · intro h
      apply topology_eq_iff_same_sheaves.mpr
      intro P
      exact ⟨fun _ => (isSheaf_iff_isSheaf_of_type ⊥ P).1 (Presheaf.isSheaf_bot P),
        fun _ => (isSheaf_iff_isSheaf_of_type J P).1 (h P)⟩
    · rintro rfl P
      exact Presheaf.isSheaf_bot P
