import OMAStatements.S_mo_330050

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits MonObj OMA.S_mo_330050

noncomputable section

universe v u

section Helpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

private lemma rmod_hom_ext {r : Mon C} {M N : RMod r} {f g : M ⟶ N} (h : f.hom = g.hom) :
    f = g := by
  rcases f with ⟨fh, fa⟩
  rcases g with ⟨gh, ga⟩
  cases h
  rfl

private lemma relativeTensor_π_act [HasFiniteColimits C]
    {ihom : C → C ⥤ C} (adj : ∀ b : C, tensorRight b ⊣ ihom b)
    {r s : Mon C} (x : Bimod r s) (M : RMod r) :
    (relativeTensorπ x M ▷ s.X) ≫ relativeTensorAct adj x M =
      (α_ M.X x.X s.X).hom ≫ (M.X ◁ x.actRight) ≫ relativeTensorπ x M := by
  have : PreservesColimitsOfSize.{0, 0} (tensorRight s.X) :=
    (adj s.X).leftAdjoint_preservesColimits
  exact map_π_preserves_coequalizer_inv_desc (tensorRight s.X) _ _ _ _

private lemma rightHom_eq_iff [HasFiniteLimits C]
    {ihom : C → C ⥤ C} (adj : ∀ b : C, tensorRight b ⊣ ihom b)
    {r s : Mon C} (x : Bimod r s) (N : RMod s) {A : C} (g : A ⟶ (ihom x.X).obj N.X) :
    g ≫ rightHomLeft adj x N = g ≫ rightHomRight adj x N ↔
      (((adj x.X).homEquiv A N.X).symm g ▷ s.X) ≫ N.act =
        (α_ A x.X s.X).hom ≫ (A ◁ x.actRight) ≫ ((adj x.X).homEquiv A N.X).symm g := by
  constructor
  · intro h
    have h1 := congrArg ((adj (x.X ⊗ s.X)).homEquiv A N.X).symm h
    simp only [rightHomLeft, rightHomRight, Adjunction.homEquiv_naturality_left_symm,
      Equiv.symm_apply_apply, Functor.flip_obj_map, curriedTensor_map_app] at h1
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
      ← whisker_exchange_assoc] at h1
    have hev : (g ▷ x.X) ≫ (adj x.X).counit.app N.X = ((adj x.X).homEquiv A N.X).symm g := by
      rw [Adjunction.homEquiv_counit]
      rfl
    rw [hev] at h1
    rw [← Iso.inv_comp_eq]
    exact h1
  · intro h
    apply ((adj (x.X ⊗ s.X)).homEquiv A N.X).symm.injective
    simp only [rightHomLeft, rightHomRight, Adjunction.homEquiv_naturality_left_symm,
      Equiv.symm_apply_apply, Functor.flip_obj_map, curriedTensor_map_app]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
      ← whisker_exchange_assoc]
    have hev : (g ▷ x.X) ≫ (adj x.X).counit.app N.X = ((adj x.X).homEquiv A N.X).symm g := by
      rw [Adjunction.homEquiv_counit]
      rfl
    rw [hev, Iso.inv_comp_eq]
    exact h

private lemma rightHom_act_ι [HasFiniteLimits C]
    {ihom : C → C ⥤ C} (adj : ∀ b : C, tensorRight b ⊣ ihom b)
    {r s : Mon C} (x : Bimod r s) (N : RMod s) :
    ((adj x.X).homEquiv _ _).symm (rightHomAct adj x N ≫ rightHomι adj x N) =
      (α_ (rightHomX adj x N) r.X x.X).hom ≫ (rightHomX adj x N ◁ x.actLeft) ≫
        ((adj x.X).homEquiv _ _).symm (rightHomι adj x N) := by
  dsimp only [rightHomAct]
  rw [equalizer.lift_ι, Equiv.symm_apply_apply]

private def tensorHomEquiv [HasFiniteLimits C] [HasFiniteColimits C]
    {ihom : C → C ⥤ C} (adj : ∀ b : C, tensorRight b ⊣ ihom b)
    {r s : Mon C} (x : Bimod r s) (M : RMod r) (N : RMod s) :
    (relativeTensorObj adj x M ⟶ N) ≃ (M ⟶ rightHomObj adj x N) where
  toFun φ :=
    let m : M.X ⟶ rightHomX adj x N :=
      equalizer.lift ((adj x.X).homEquiv M.X N.X (relativeTensorπ x M ≫ φ.hom)) (by
        rw [rightHom_eq_iff]
        rw [Equiv.symm_apply_apply, comp_whiskerRight_assoc, ← φ.act_hom]
        rw [← Category.assoc]
        rw [relativeTensor_π_act, Category.assoc, Category.assoc])
    { hom := m
      act_hom := by
        apply equalizer.hom_ext
        apply ((adj x.X).homEquiv _ _).symm.injective
        have hm : m ≫ rightHomι adj x N =
            (adj x.X).homEquiv M.X N.X (relativeTensorπ x M ≫ φ.hom) :=
          equalizer.lift_ι _ _
        rw [Category.assoc, hm, Adjunction.homEquiv_naturality_left_symm]
        rw [Category.assoc (m ▷ r.X), Adjunction.homEquiv_naturality_left_symm, rightHom_act_ι]
        simp only [Functor.flip_obj_map, curriedTensor_map_app, Equiv.symm_apply_apply]
        rw [← Category.assoc]
        have hcond : (M.act ▷ x.X) ≫ relativeTensorπ x M =
            (α_ M.X r.X x.X).hom ≫ (M.X ◁ x.actLeft) ≫ relativeTensorπ x M := by
          simpa only [Category.assoc] using
            coequalizer.condition (relativeTensorLeft x M) (relativeTensorRight x M)
        rw [hcond, Category.assoc, Category.assoc]
        slice_rhs 1 2 => rw [associator_naturality_left]
        slice_rhs 2 3 => rw [← whisker_exchange]
        have hl : (m ▷ x.X) ≫ ((adj x.X).homEquiv _ _).symm (rightHomι adj x N) =
            relativeTensorπ x M ≫ φ.hom := by
          change (tensorRight x.X).map m ≫ _ = _
          rw [← Adjunction.homEquiv_naturality_left_symm, hm, Equiv.symm_apply_apply]
        slice_rhs 3 4 => rw [hl] }
  invFun θ :=
    let q : relativeTensorX x M ⟶ N.X :=
      coequalizer.desc (((adj x.X).homEquiv M.X N.X).symm (θ.hom ≫ rightHomι adj x N)) (by
        have h1 : (M.act ▷ x.X) ≫
            ((adj x.X).homEquiv M.X N.X).symm (θ.hom ≫ rightHomι adj x N) =
            ((adj x.X).homEquiv _ _).symm ((M.act ≫ θ.hom) ≫ rightHomι adj x N) := by
          rw [Category.assoc, Adjunction.homEquiv_naturality_left_symm (adj x.X) M.act]
          rfl
        rw [h1, θ.act_hom, Category.assoc (θ.hom ▷ r.X)]
        rw [Adjunction.homEquiv_naturality_left_symm, rightHom_act_ι]
        simp only [Functor.flip_obj_map, curriedTensor_map_app, Category.assoc]
        slice_lhs 1 2 => rw [associator_naturality_left]
        slice_lhs 2 3 => rw [← whisker_exchange]
        have h2 : (θ.hom ▷ x.X) ≫
            ((adj x.X).homEquiv (rightHomX adj x N) N.X).symm (rightHomι adj x N) =
            ((adj x.X).homEquiv M.X N.X).symm (θ.hom ≫ rightHomι adj x N) := by
          rw [Adjunction.homEquiv_naturality_left_symm]
          rfl
        rw [Category.assoc, h2])
    { hom := q
      act_hom := by
        have : PreservesColimitsOfSize.{0, 0} (tensorRight s.X) :=
          (adj s.X).leftAdjoint_preservesColimits
        refine (cancel_epi ((tensorRight s.X).map (relativeTensorπ x M))).1 ?_
        dsimp only [Functor.flip_obj_map, curriedTensor_map_app]
        have hq : relativeTensorπ x M ≫ q =
            ((adj x.X).homEquiv M.X N.X).symm (θ.hom ≫ rightHomι adj x N) :=
          coequalizer.π_desc _ _
        rw [← Category.assoc, relativeTensor_π_act, Category.assoc, Category.assoc, hq]
        rw [← comp_whiskerRight_assoc, hq]
        have heq : (θ.hom ≫ rightHomι adj x N) ≫ rightHomLeft adj x N =
            (θ.hom ≫ rightHomι adj x N) ≫ rightHomRight adj x N := by
          rw [Category.assoc, Category.assoc, equalizer.condition]
        exact ((rightHom_eq_iff adj x N (θ.hom ≫ rightHomι adj x N)).1 heq).symm }
  left_inv φ := by
    apply rmod_hom_ext
    apply coequalizer.hom_ext
    dsimp only
    rw [coequalizer.π_desc, equalizer.lift_ι, Equiv.symm_apply_apply]
  right_inv θ := by
    apply rmod_hom_ext
    apply equalizer.hom_ext
    dsimp only
    rw [equalizer.lift_ι, coequalizer.π_desc, Equiv.apply_symm_apply]

private lemma tensorHomEquiv_hom_ι [HasFiniteLimits C] [HasFiniteColimits C]
    {ihom : C → C ⥤ C} (adj : ∀ b : C, tensorRight b ⊣ ihom b)
    {r s : Mon C} (x : Bimod r s) {M : RMod r} {N : RMod s}
    (φ : relativeTensorObj adj x M ⟶ N) :
    (tensorHomEquiv adj x M N φ).hom ≫ rightHomι adj x N =
      (adj x.X).homEquiv M.X N.X (relativeTensorπ x M ≫ φ.hom) :=
  equalizer.lift_ι _ _

private lemma π_tensorHomEquiv_symm_hom [HasFiniteLimits C] [HasFiniteColimits C]
    {ihom : C → C ⥤ C} (adj : ∀ b : C, tensorRight b ⊣ ihom b)
    {r s : Mon C} (x : Bimod r s) {M : RMod r} {N : RMod s}
    (θ : M ⟶ rightHomObj adj x N) :
    relativeTensorπ x M ≫ ((tensorHomEquiv adj x M N).symm θ).hom =
      ((adj x.X).homEquiv M.X N.X).symm (θ.hom ≫ rightHomι adj x N) :=
  coequalizer.π_desc _ _

private lemma tensorHomEquiv_naturality_left_symm [HasFiniteLimits C] [HasFiniteColimits C]
    {ihom : C → C ⥤ C} (adj : ∀ b : C, tensorRight b ⊣ ihom b)
    {r s : Mon C} (x : Bimod r s) {M' M : RMod r} {N : RMod s}
    (f : M' ⟶ M) (θ : M ⟶ rightHomObj adj x N) :
    let fm : relativeTensorObj adj x M' ⟶ relativeTensorObj adj x M := (relativeTensor adj x).map f
    (tensorHomEquiv adj x M' N).symm (f ≫ θ) = fm ≫ (tensorHomEquiv adj x M N).symm θ := by
  intro fm
  apply rmod_hom_ext
  apply coequalizer.hom_ext
  have hfm : relativeTensorπ x M' ≫ fm.hom = (f.hom ▷ x.X) ≫ relativeTensorπ x M :=
    coequalizer.π_desc _ _
  have h1 : relativeTensorπ x M' ≫ ((tensorHomEquiv adj x M' N).symm (f ≫ θ)).hom =
      ((adj x.X).homEquiv M'.X N.X).symm ((f.hom ≫ θ.hom) ≫ rightHomι adj x N) :=
    π_tensorHomEquiv_symm_hom adj x (f ≫ θ)
  have h2 : relativeTensorπ x M' ≫ (fm ≫ (tensorHomEquiv adj x M N).symm θ).hom =
      (f.hom ▷ x.X) ≫ ((adj x.X).homEquiv M.X N.X).symm (θ.hom ≫ rightHomι adj x N) := by
    change relativeTensorπ x M' ≫ (fm.hom ≫ ((tensorHomEquiv adj x M N).symm θ).hom) = _
    rw [← Category.assoc, hfm, Category.assoc, π_tensorHomEquiv_symm_hom]
  rw [h1, h2, Category.assoc, Adjunction.homEquiv_naturality_left_symm]
  rfl

private lemma tensorHomEquiv_naturality_right [HasFiniteLimits C] [HasFiniteColimits C]
    {ihom : C → C ⥤ C} (adj : ∀ b : C, tensorRight b ⊣ ihom b)
    {r s : Mon C} (x : Bimod r s) {M : RMod r} {N N' : RMod s}
    (φ : relativeTensorObj adj x M ⟶ N) (g : N ⟶ N') :
    let gm : rightHomObj adj x N ⟶ rightHomObj adj x N' := (rightHom adj x).map g
    tensorHomEquiv adj x M N' (φ ≫ g) = tensorHomEquiv adj x M N φ ≫ gm := by
  intro gm
  apply rmod_hom_ext
  apply equalizer.hom_ext
  have hgm : gm.hom ≫ rightHomι adj x N' = rightHomι adj x N ≫ (ihom x.X).map g.hom :=
    equalizer.lift_ι _ _
  have h1 : (tensorHomEquiv adj x M N' (φ ≫ g)).hom ≫ rightHomι adj x N' =
      (adj x.X).homEquiv M.X N'.X (relativeTensorπ x M ≫ (φ.hom ≫ g.hom)) :=
    tensorHomEquiv_hom_ι adj x (φ ≫ g)
  have h2 : (tensorHomEquiv adj x M N φ ≫ gm).hom ≫ rightHomι adj x N' =
      (adj x.X).homEquiv M.X N.X (relativeTensorπ x M ≫ φ.hom) ≫ (ihom x.X).map g.hom := by
    change ((tensorHomEquiv adj x M N φ).hom ≫ gm.hom) ≫ rightHomι adj x N' = _
    rw [Category.assoc, hgm, ← Category.assoc, tensorHomEquiv_hom_ι]
  rw [h1, h2, ← Category.assoc, Adjunction.homEquiv_naturality_right]

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_330050.main := by
  intro C _ _ _ _ ihom adj r s x
  exact ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun M N => tensorHomEquiv adj x M N
      homEquiv_naturality_left_symm := fun f θ =>
        tensorHomEquiv_naturality_left_symm adj x f θ
      homEquiv_naturality_right := fun φ g =>
        tensorHomEquiv_naturality_right adj x φ g }⟩

end
