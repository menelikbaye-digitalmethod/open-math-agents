import OMAStatements.S_mo_292555

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_292555.main := by
  intro A B _ _ _ L _ _ _ _ _ _ _ _ s m hs
  let W := (MorphismProperty.isomorphisms B).inverseImage L
  have hWs : W s := hs
  obtain ⟨ψ, hψ⟩ := (⟨m, s, hWs⟩ : W.LeftFraction _ _).exists_rightFraction
  dsimp at hψ
  let t := pullback.lift ψ.f ψ.s hψ.symm
  obtain ⟨ω, hω⟩ := (⟨pullback.snd s m, ψ.s, ψ.hs⟩ : W.LeftFraction _ _).exists_rightFraction
  dsimp at hω
  have heq : (ω.s ≫ pullback.fst s m) ≫ s = ((ω.f ≫ t) ≫ pullback.fst s m) ≫ s := by
    rw [Category.assoc, pullback.condition, reassoc_of% hω, hψ,
      Category.assoc, Category.assoc, pullback.lift_fst_assoc]
  obtain ⟨_, u, hu, hu_eq⟩ := MorphismProperty.HasRightCalculusOfFractions.ext _ _ s hWs heq
  have hmaps : u ≫ ω.s = u ≫ ω.f ≫ t := pullback.hom_ext
    (by simpa only [Category.assoc] using hu_eq)
    (by rw [Category.assoc, Category.assoc, Category.assoc, hω, pullback.lift_snd])
  have : IsIso (L.map ψ.s) := ψ.hs
  have : IsIso (L.map u) := hu
  have : IsIso (L.map ω.s) := ω.hs
  refine ⟨⟨inv (L.map ψ.s) ≫ L.map t, (cancel_epi (L.map ω.s)).1 ?_, ?_⟩⟩
  · rw [Category.comp_id, ← Category.assoc, ← L.map_comp, hω, L.map_comp,
      Category.assoc, IsIso.hom_inv_id_assoc, ← L.map_comp]
    exact (cancel_epi (L.map u)).1
      (by simpa only [← L.map_comp, Category.assoc] using congrArg L.map hmaps.symm)
  · rw [Category.assoc, ← L.map_comp, pullback.lift_snd, IsIso.inv_hom_id]
