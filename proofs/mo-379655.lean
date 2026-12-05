import OMAStatements.S_mo_379655

namespace OMA.P_mo_379655

open CategoryTheory CategoryTheory.Limits Functor OMA.S_mo_379655

private def prodExpAdj (E : Type) : prodFunctor E ⊣ expFunctor E :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun f => TypeCat.ofHom fun x e => f (e, x)
          invFun := fun g => TypeCat.ofHom fun p => g p.2 p.1
          left_inv := fun _ => by ext ⟨e, x⟩; rfl
          right_inv := fun _ => by ext x; funext e; rfl }
      homEquiv_naturality_left_symm := fun _ _ => by ext ⟨e, x⟩; rfl
      homEquiv_naturality_right := fun _ _ => by ext x; funext e; rfl }

private lemma prodFunctor_isLeftKanExtension (E : Type) :
    (prodFunctor E).IsLeftKanExtension
      (Iso.refl (FintypeCat.incl.{0} ⋙ prodFunctor E)).hom where
  nonempty_isUniversal := ⟨IsInitial.ofUniqueHom
    (fun s =>
      let desc : prodFunctor E ⟶ s.right :=
        { app := fun _ => TypeCat.ofHom fun p =>
            s.right.map (TypeCat.ofHom fun _ : PUnit => p.2)
              (s.hom.app (FintypeCat.of PUnit) (p.1, PUnit.unit))
          naturality := fun {_ _} f => by
            ext ⟨e, x⟩
            change s.right.map (TypeCat.ofHom fun _ : PUnit => f x)
                (s.hom.app (FintypeCat.of PUnit) (e, PUnit.unit)) =
              s.right.map f (s.right.map (TypeCat.ofHom fun _ : PUnit => x)
                (s.hom.app (FintypeCat.of PUnit) (e, PUnit.unit)))
            have hf : (TypeCat.ofHom fun _ : PUnit => x) ≫ f =
                TypeCat.ofHom (fun _ : PUnit => f x) := rfl
            rw [← hf, s.right.map_comp]
            rfl }
      StructuredArrow.homMk desc (by
        ext S ⟨e, x⟩
        change s.right.map (TypeCat.ofHom fun _ : PUnit => x)
            (s.hom.app (FintypeCat.of PUnit) (e, PUnit.unit)) =
          s.hom.app S (e, x)
        have hnat := congrArg (fun φ => φ (e, PUnit.unit))
          (s.hom.naturality (FintypeCat.homMk (X := FintypeCat.of PUnit) (Y := S) fun _ => x))
        exact hnat.symm))
    (fun s m => by
      apply StructuredArrow.hom_ext
      let mr : prodFunctor E ⟶ s.right := m.right
      show mr = _
      ext X ⟨e, x⟩
      change mr.app X (e, x) =
        s.right.map (TypeCat.ofHom fun _ : PUnit => x)
          (s.hom.app (FintypeCat.of PUnit) (e, PUnit.unit))
      have hnat := congrArg (fun φ => φ (e, PUnit.unit))
        (mr.naturality (TypeCat.ofHom fun _ : PUnit => x))
      have hw := congrArg (fun φ => φ (e, PUnit.unit))
        (NatTrans.congr_app (StructuredArrow.w m) (FintypeCat.of PUnit))
      change mr.app X (e, x) =
        s.right.map (TypeCat.ofHom fun _ : PUnit => x) (mr.app PUnit (e, PUnit.unit)) at hnat
      change mr.app PUnit (e, PUnit.unit) =
        s.hom.app (FintypeCat.of PUnit) (e, PUnit.unit) at hw
      rw [hnat, hw])⟩

private lemma expFunctor_isLeftKanExtension (E : Type) [Finite E] :
    (expFunctor E).IsLeftKanExtension
      (Iso.refl (FintypeCat.incl.{0} ⋙ expFunctor E)).hom where
  nonempty_isUniversal := ⟨IsInitial.ofUniqueHom
    (fun s =>
      let desc : expFunctor E ⟶ s.right :=
        { app := fun _ => TypeCat.ofHom fun f =>
            s.right.map (TypeCat.ofHom f) (s.hom.app (FintypeCat.of E) id)
          naturality := fun {_ _} u => by
            ext f
            change s.right.map (TypeCat.ofHom (u ∘ f)) (s.hom.app (FintypeCat.of E) id) =
              s.right.map u (s.right.map (TypeCat.ofHom f) (s.hom.app (FintypeCat.of E) id))
            have hf : TypeCat.ofHom f ≫ u = TypeCat.ofHom (u ∘ f) := rfl
            rw [← hf, s.right.map_comp]
            rfl }
      StructuredArrow.homMk desc (by
        ext S f
        change s.right.map (TypeCat.ofHom f) (s.hom.app (FintypeCat.of E) id) = s.hom.app S f
        have hnat := ConcreteCategory.congr_hom
          (s.hom.naturality (FintypeCat.homMk (X := FintypeCat.of E) (Y := S) f)) id
        exact hnat.symm))
    (fun s m => by
      apply StructuredArrow.hom_ext
      ext X f
      change m.right.app X f = s.right.map (TypeCat.ofHom f) (s.hom.app (FintypeCat.of E) id)
      have hnat := ConcreteCategory.congr_hom (m.right.naturality (TypeCat.ofHom f)) id
      have hw := ConcreteCategory.congr_hom
        (NatTrans.congr_app (StructuredArrow.w m) (FintypeCat.of E)) id
      change m.right.app X f = s.right.map (TypeCat.ofHom f) (m.right.app E id) at hnat
      change m.right.app E id = s.hom.app (FintypeCat.of E) id at hw
      rw [hnat, hw])⟩

private lemma isLeftKanExtension_of_domIso {F G : FintypeCat.{0} ⥤ Type} {Fhat : Type ⥤ Type}
    (e : F ≅ G) (α : G ⟶ FintypeCat.incl.{0} ⋙ Fhat) [Fhat.IsLeftKanExtension α] :
    Fhat.IsLeftKanExtension (e.hom ≫ α) where
  nonempty_isUniversal := ⟨IsInitial.ofUniqueHom
    (fun s =>
      let γ : Fhat ⟶ s.right := Fhat.descOfIsLeftKanExtension α s.right (e.inv ≫ s.hom)
      StructuredArrow.homMk γ (by
        change (e.hom ≫ α) ≫ whiskerLeft FintypeCat.incl.{0} γ = s.hom
        rw [Category.assoc, Functor.descOfIsLeftKanExtension_fac, Iso.hom_inv_id_assoc]))
    (fun s m => by
      apply StructuredArrow.hom_ext
      let mr : Fhat ⟶ s.right := m.right
      show mr = Fhat.descOfIsLeftKanExtension α s.right (e.inv ≫ s.hom)
      apply Functor.hom_ext_of_isLeftKanExtension Fhat α
      have hw : e.hom ≫ α ≫ whiskerLeft FintypeCat.incl.{0} mr = s.hom := by
        rw [← Category.assoc]
        exact StructuredArrow.w m
      have hfac : α ≫ whiskerLeft FintypeCat.incl.{0}
          (Fhat.descOfIsLeftKanExtension α s.right (e.inv ≫ s.hom)) = e.inv ≫ s.hom :=
        Functor.descOfIsLeftKanExtension_fac Fhat α s.right (e.inv ≫ s.hom)
      rw [hfac]
      have := congrArg (fun t => e.inv ≫ t) hw
      simpa [Category.assoc] using this)⟩

private lemma isIso_of_isLeftKanExtension {F : FintypeCat.{0} ⥤ Type} {Fhat : Type ⥤ Type}
    {α : F ⟶ FintypeCat.incl.{0} ⋙ Fhat} [Fhat.IsLeftKanExtension α] :
    IsIso α := by
  have : FintypeCat.incl.{0}.HasPointwiseLeftKanExtension F := fun Y => by
    let Φ := CostructuredArrow.pre FintypeCat.Skeleton.incl.{0} FintypeCat.incl.{0} Y
    have : HasColimit (Φ ⋙ CostructuredArrow.proj FintypeCat.incl.{0} Y ⋙ F) :=
      inferInstance
    exact hasColimit_of_equivalence_comp Φ.asEquivalence
  exact (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension Fhat α).isIso_hom

private noncomputable def rightAdjointIsoExp {L R : Type ⥤ Type} (adj : L ⊣ R) :
    R ≅ expFunctor (L.obj PUnit) :=
  NatIso.ofComponents
    (fun Y =>
      { hom := TypeCat.ofHom fun y e =>
          ((adj.homEquiv PUnit Y).symm (TypeCat.ofHom fun _ => y)) e
        inv := TypeCat.ofHom fun f => (adj.homEquiv PUnit Y (TypeCat.ofHom f)) PUnit.unit
        hom_inv_id := by
          ext y
          change ((adj.homEquiv PUnit Y)
            ((adj.homEquiv PUnit Y).symm (TypeCat.ofHom fun _ => y))) PUnit.unit = y
          simp
        inv_hom_id := by
          ext f
          funext e
          have heq : (TypeCat.ofHom fun _ : PUnit =>
              (adj.homEquiv PUnit Y (TypeCat.ofHom f)) PUnit.unit) =
              adj.homEquiv PUnit Y (TypeCat.ofHom f) := by
            ext ⟨⟩; rfl
          change ((adj.homEquiv PUnit Y).symm _) e = f e
          rw [heq, Equiv.symm_apply_apply]
          rfl })
    (fun {_ _} u => by
      ext y
      funext e
      have h := adj.homEquiv_naturality_right_symm (TypeCat.ofHom fun _ : PUnit => y) u
      have hcomp : (TypeCat.ofHom fun _ : PUnit => y) ≫ R.map u =
          TypeCat.ofHom (fun _ : PUnit => R.map u y) := by ext ⟨⟩; rfl
      rw [hcomp] at h
      exact ConcreteCategory.congr_hom h e)

private noncomputable def leftAdjointIsoProd {L R : Type ⥤ Type} (adj : L ⊣ R) :
    L ≅ prodFunctor (L.obj PUnit) :=
  (adj.ofNatIsoRight (rightAdjointIsoExp adj)).leftAdjointUniq (prodExpAdj (L.obj PUnit))

private def finRange (E : Type) : Type ⥤ Type where
  obj X := {f : E → X // (Set.range f).Finite}
  map u := TypeCat.ofHom fun f => ⟨u ∘ f.1, by rw [Set.range_comp]; exact f.2.image u⟩

private lemma finite_of_exp_isLeftKanExtension {G : FintypeCat.{0} ⥤ Type} {E : Type}
    (β : G ⟶ FintypeCat.incl.{0} ⋙ expFunctor E) [(expFunctor E).IsLeftKanExtension β] :
    Finite E := by
  let ι : finRange E ⟶ expFunctor E :=
    { app := fun _ => TypeCat.ofHom Subtype.val }
  let β' : G ⟶ FintypeCat.incl.{0} ⋙ finRange E :=
    { app := fun S => TypeCat.ofHom fun x =>
        ⟨β.app S x, by have : Finite (FintypeCat.incl.{0}.obj S) := S.property; exact Set.toFinite _⟩
      naturality := fun {_ _} u => by
        ext x
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (β.naturality u) x }
  have hβ : β' ≫ whiskerLeft FintypeCat.incl.{0} ι = β := by
    ext S x; rfl
  let γ : expFunctor E ⟶ finRange E :=
    (expFunctor E).descOfIsLeftKanExtension β (finRange E) β'
  have hγ : γ ≫ ι = 𝟙 (expFunctor E) := by
    apply Functor.hom_ext_of_isLeftKanExtension (expFunctor E) β
    rw [whiskerLeft_comp, ← Category.assoc, Functor.descOfIsLeftKanExtension_fac, hβ,
      whiskerLeft_id', Category.comp_id]
  have hid : (γ.app E id).1 = id :=
    congrArg (fun φ => φ (id : E → E)) (NatTrans.congr_app hγ E)
  have hfin : (Set.univ : Set E).Finite := by
    simpa [hid, Set.range_id] using (γ.app E id).2
  exact Set.finite_univ_iff.mp hfin

end OMA.P_mo_379655

open CategoryTheory CategoryTheory.Limits Functor OMA.S_mo_379655 OMA.P_mo_379655 in
theorem OMA.solution : type_of% @OMA.S_mo_379655.main := by
  have hRight : ∀ F : FintypeCat.{0} ⥤ Type,
      HasRightDual F ↔
        ∃ (E : Type) (_ : Finite E),
          Nonempty (F ≅ FintypeCat.incl.{0} ⋙ prodFunctor E) := by
    intro F
    constructor
    · rintro ⟨G, Fhat, Ghat, αF, αG, hF, hG, ⟨adj⟩⟩
      have : IsIso αF := isIso_of_isLeftKanExtension
      let eR : Ghat ≅ expFunctor (Fhat.obj PUnit) := rightAdjointIsoExp adj
      let eL : Fhat ≅ prodFunctor (Fhat.obj PUnit) := leftAdjointIsoProd adj
      have : (expFunctor (Fhat.obj PUnit)).IsLeftKanExtension
          (αG ≫ whiskerLeft FintypeCat.incl.{0} eR.hom) :=
        Functor.isLeftKanExtension_of_iso eR αG _ rfl
      have : Finite (Fhat.obj PUnit) :=
        finite_of_exp_isLeftKanExtension (αG ≫ whiskerLeft FintypeCat.incl.{0} eR.hom)
      exact ⟨Fhat.obj PUnit, inferInstance, ⟨asIso αF ≪≫ isoWhiskerLeft _ eL⟩⟩
    · rintro ⟨E, _, ⟨e⟩⟩
      have := prodFunctor_isLeftKanExtension E
      have := expFunctor_isLeftKanExtension E
      have hF : (prodFunctor E).IsLeftKanExtension e.hom := by
        simpa using isLeftKanExtension_of_domIso e (Iso.refl _).hom
      exact ⟨FintypeCat.incl.{0} ⋙ expFunctor E, prodFunctor E, expFunctor E,
        e.hom, (Iso.refl _).hom, hF, inferInstance, ⟨prodExpAdj E⟩⟩
  have hLeft : ∀ F : FintypeCat.{0} ⥤ Type,
      HasLeftDual F ↔
        ∃ (E : Type) (_ : Finite E),
          Nonempty (F ≅ FintypeCat.incl.{0} ⋙ expFunctor E) := by
    intro F
    constructor
    · rintro ⟨G, Fhat, Ghat, αF, αG, hF, hG, ⟨adj⟩⟩
      have : IsIso αF := isIso_of_isLeftKanExtension
      let eR : Fhat ≅ expFunctor (Ghat.obj PUnit) := rightAdjointIsoExp adj
      have : (expFunctor (Ghat.obj PUnit)).IsLeftKanExtension
          (αF ≫ whiskerLeft FintypeCat.incl.{0} eR.hom) :=
        Functor.isLeftKanExtension_of_iso eR αF _ rfl
      have : Finite (Ghat.obj PUnit) :=
        finite_of_exp_isLeftKanExtension (αF ≫ whiskerLeft FintypeCat.incl.{0} eR.hom)
      exact ⟨Ghat.obj PUnit, inferInstance, ⟨asIso αF ≪≫ isoWhiskerLeft _ eR⟩⟩
    · rintro ⟨E, _, ⟨e⟩⟩
      have := prodFunctor_isLeftKanExtension E
      have := expFunctor_isLeftKanExtension E
      have hF : (expFunctor E).IsLeftKanExtension e.hom := by
        simpa using isLeftKanExtension_of_domIso e (Iso.refl _).hom
      exact ⟨FintypeCat.incl.{0} ⋙ prodFunctor E, expFunctor E, prodFunctor E,
        e.hom, (Iso.refl _).hom, hF, inferInstance, ⟨prodExpAdj E⟩⟩
  refine ⟨hRight, hLeft, prodFunctor_isLeftKanExtension ℕ,
    (prodExpAdj ℕ).leftAdjoint_preservesColimits, ?_, ?_⟩
  · intro h
    obtain ⟨E, _, ⟨e⟩⟩ := (hRight _).mp h
    let eqv : ℕ ≃ E :=
      (Equiv.prodPUnit ℕ).symm.trans
        ((Iso.toEquiv (e.app (FintypeCat.of PUnit))).trans (Equiv.prodPUnit E))
    have : Finite ℕ := Finite.of_equiv E eqv.symm
    exact not_finite ℕ
  · intro h
    obtain ⟨E, _, ⟨e⟩⟩ := (hLeft _).mp h
    let eqv : ℕ × Bool ≃ (E → Bool) := Iso.toEquiv (e.app (FintypeCat.of Bool))
    have : Finite (ℕ × Bool) := Finite.of_equiv (E → Bool) eqv.symm
    have : Finite ℕ := Finite.of_injective (fun n : ℕ => (n, true)) (fun _ _ h => (Prod.mk.inj h).1)
    exact not_finite ℕ
