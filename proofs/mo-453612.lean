import OMAStatements.S_mo_453612

namespace OMA.Helpers_mo_453612

open CategoryTheory Limits OMA.S_mo_453612

universe v u v' u'

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] (ℬ : ObjectProperty 𝒜) [ℬ.ContainsZero]
  (hproj : ∀ X : 𝒜, ℬ X → Projective X)
  {𝒟 : Type u'} [Category.{v'} 𝒟] [Preadditive 𝒟]

/-- The inclusion `ℬ ⥤ ℬ(𝒜)`. -/
noncomputable abbrev incl : ℬ.FullSubcategory ⥤ (presented ℬ).FullSubcategory :=
  ObjectProperty.ιOfLE (le_presented ℬ)

include hproj in
/-- Any cocone over the comma diagram is additive in the arrow. -/
theorem cocone_add (F : ℬ.FullSubcategory ⥤ 𝒟) [F.Additive] (Y : (presented ℬ).FullSubcategory)
    (s : Cocone (CostructuredArrow.proj (incl ℬ) Y ⋙ F)) (b : ℬ.FullSubcategory)
    (v w u : (incl ℬ).obj b ⟶ Y) (hu : u = v + w) :
    (show F.obj b ⟶ s.pt from s.ι.app (CostructuredArrow.mk u)) =
      (show F.obj b ⟶ s.pt from s.ι.app (CostructuredArrow.mk v)) +
        (show F.obj b ⟶ s.pt from s.ι.app (CostructuredArrow.mk w)) := by
  obtain ⟨B₁, B₀, f, g, hw, h1, h0, hepi, hex⟩ := Y.property
  have := hproj _ b.property
  let X0 : ℬ.FullSubcategory := ⟨B₀, h0⟩
  let p : (incl ℬ).obj X0 ⟶ Y := ObjectProperty.homMk g
  let t : ((incl ℬ).obj b ⟶ Y) → (F.obj b ⟶ s.pt) := fun u => s.ι.app (CostructuredArrow.mk u)
  let sp : F.obj X0 ⟶ s.pt := s.ι.app (CostructuredArrow.mk p)
  have key : ∀ (a : b ⟶ X0) (u : (incl ℬ).obj b ⟶ Y), a.hom ≫ g = u.hom →
      t u = F.map a ≫ sp := by
    intro a u ha
    exact (s.w (CostructuredArrow.homMk a (by ext; simpa [p] using ha) :
      CostructuredArrow.mk u ⟶ CostructuredArrow.mk p)).symm
  let lv : b ⟶ X0 := ObjectProperty.homMk (Projective.factorThru v.hom g)
  let lw : b ⟶ X0 := ObjectProperty.homMk (Projective.factorThru w.hom g)
  have hadd : ∀ {X Y' : ℬ.FullSubcategory} (x y : X ⟶ Y'), (x + y).hom = x.hom + y.hom :=
    fun _ _ => rfl
  have hadd' : ∀ {X Y' : (presented ℬ).FullSubcategory} (x y : X ⟶ Y'),
      (x + y).hom = x.hom + y.hom := fun _ _ => rfl
  subst hu
  show t (v + w) = t v + t w
  rw [key (lv + lw) (v + w) (by rw [hadd, Preadditive.add_comp, hadd']; simp [lv, lw]),
    key lv v (by simp [lv]), key lw w (by simp [lw]), F.map_add, Preadditive.add_comp]

include hproj in
theorem hasColimit (F : ℬ.FullSubcategory ⥤ 𝒟) [F.Additive] [HasCokernels 𝒟]
    (Y : (presented ℬ).FullSubcategory) :
    HasColimit (CostructuredArrow.proj (incl ℬ) Y ⋙ F) := by
  obtain ⟨B₁, B₀, f, g, hw, h1, h0, hepi, hex⟩ := Y.property
  let X1 : ℬ.FullSubcategory := ⟨B₁, h1⟩
  let X0 : ℬ.FullSubcategory := ⟨B₀, h0⟩
  let d : X1 ⟶ X0 := ObjectProperty.homMk f
  let p : (incl ℬ).obj X0 ⟶ Y := ObjectProperty.homMk g
  have proj : ∀ b : ℬ.FullSubcategory, Projective b.obj := fun b => hproj _ b.property
  let lift : ∀ {b : ℬ.FullSubcategory}, ((incl ℬ).obj b ⟶ Y) → (b ⟶ X0) := fun {b} u =>
    have := proj b; ObjectProperty.homMk (Projective.factorThru u.hom g)
  have lift_fac : ∀ {b} (u : (incl ℬ).obj b ⟶ Y), (lift u).hom ≫ g = u.hom := by
    intro b u
    have := proj b
    simp [lift]
  have wd : ∀ {b : ℬ.FullSubcategory} (a a' : b ⟶ X0), a.hom ≫ g = a'.hom ≫ g →
      F.map a ≫ cokernel.π (F.map d) = F.map a' ≫ cokernel.π (F.map d) := by
    intro b a a' h
    have := proj b
    have h0 : (a.hom - a'.hom) ≫ (ShortComplex.mk f g hw).g = 0 := by
      simp [Preadditive.sub_comp, h]
    let h' : b ⟶ X1 := ObjectProperty.homMk (hex.liftFromProjective (a.hom - a'.hom) h0)
    have hadd : ∀ {X Y : ℬ.FullSubcategory} (x y : X ⟶ Y), (x + y).hom = x.hom + y.hom :=
      fun _ _ => rfl
    have : a = h' ≫ d + a' := by
      ext
      rw [hadd]
      have hl := hex.liftFromProjective_comp (a.hom - a'.hom) h0
      simp only [ObjectProperty.FullSubcategory.comp_hom, h', d, ObjectProperty.homMk_hom]
      simp only at hl
      rw [hl, sub_add_cancel]
    rw [this, F.map_add, F.map_comp, Preadditive.add_comp, Category.assoc, cokernel.condition,
      comp_zero, zero_add]
  let c : Cocone (CostructuredArrow.proj (incl ℬ) Y ⋙ F) :=
    { pt := cokernel (F.map d)
      ι :=
        { app := fun j => F.map (lift j.hom) ≫ cokernel.π (F.map d)
          naturality := by
            intro j j' φ
            simp only [Functor.comp_obj, Functor.comp_map,
              CostructuredArrow.proj_map, Functor.const_obj_obj, Functor.const_obj_map,
              Category.comp_id]
            refine (F.map_comp_assoc _ _ _).symm.trans ?_
            apply wd
            have hφ := congrArg InducedCategory.Hom.hom (CostructuredArrow.w φ)
            simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.ιOfLE_map,
              ObjectProperty.homMk_hom] at hφ
            show (φ.left ≫ lift j'.hom).hom ≫ g = (lift j.hom).hom ≫ g
            rw [ObjectProperty.FullSubcategory.comp_hom, Category.assoc, lift_fac, lift_fac]
            exact hφ } }
  let sp : ∀ s : Cocone (CostructuredArrow.proj (incl ℬ) Y ⋙ F), F.obj X0 ⟶ s.pt :=
    fun s => s.ι.app (CostructuredArrow.mk p)
  have sp_fac : ∀ (s : Cocone (CostructuredArrow.proj (incl ℬ) Y ⋙ F))
      (j : CostructuredArrow (incl ℬ) Y), F.map (lift j.hom) ≫ sp s = s.ι.app j :=
    fun s j => s.w (CostructuredArrow.homMk (lift j.hom) (by ext; simp [p, lift_fac]) :
      j ⟶ CostructuredArrow.mk p)
  have sp_zero : ∀ s : Cocone (CostructuredArrow.proj (incl ℬ) Y ⋙ F), F.map d ≫ sp s = 0 := by
    intro s
    have e1 : F.map d ≫ sp s = s.ι.app (CostructuredArrow.mk ((incl ℬ).map d ≫ p)) :=
      s.w (CostructuredArrow.homMk d rfl :
        CostructuredArrow.mk ((incl ℬ).map d ≫ p) ⟶ CostructuredArrow.mk p)
    have e2 : F.map (0 : X1 ⟶ X0) ≫ sp s =
        s.ι.app (CostructuredArrow.mk ((incl ℬ).map d ≫ p)) :=
      s.w (CostructuredArrow.homMk (0 : X1 ⟶ X0) (by ext; simp [d, p, hw]) :
        CostructuredArrow.mk ((incl ℬ).map d ≫ p) ⟶ CostructuredArrow.mk p)
    rw [e1, ← e2, F.map_zero, zero_comp]
  have h1 : F.map (lift p) ≫ cokernel.π (F.map d) = cokernel.π (F.map d) := by
    rw [wd (lift p) (𝟙 X0) (by simp [lift_fac, p]), F.map_id, Category.id_comp]
  have hc : IsColimit c :=
    { desc := fun s => cokernel.desc _ (sp s) (sp_zero s)
      fac := fun s j => by
        change (F.map (lift j.hom) ≫ cokernel.π (F.map d)) ≫ cokernel.desc _ (sp s) (sp_zero s) = _
        rw [Category.assoc, cokernel.π_desc]
        exact sp_fac s j
      uniq := fun s m hm => by
        apply coequalizer.hom_ext
        change cokernel.π (F.map d) ≫ m = cokernel.π (F.map d) ≫ cokernel.desc _ (sp s) (sp_zero s)
        have h2 : (F.map (lift p) ≫ cokernel.π (F.map d)) ≫ m = sp s := hm (CostructuredArrow.mk p)
        rw [cokernel.π_desc, ← h2, h1] }
  exact ⟨⟨⟨c, hc⟩⟩⟩

include hproj in
theorem additive_lan (F : ℬ.FullSubcategory ⥤ 𝒟) [F.Additive]
    [(incl ℬ).HasPointwiseLeftKanExtension F] :
    ((incl ℬ).pointwiseLeftKanExtension F).Additive where
  map_add {X Y a b} := by
    apply colimit.hom_ext
    intro j
    simp only [Functor.pointwiseLeftKanExtension_map]
    erw [Preadditive.comp_add, colimit.ι_desc, colimit.ι_desc, colimit.ι_desc]
    exact cocone_add ℬ hproj F Y (colimit.cocone _) j.left (j.hom ≫ a) (j.hom ≫ b) _
      (Preadditive.comp_add _ _ _ _ _ _)

end OMA.Helpers_mo_453612

open CategoryTheory Limits OMA.S_mo_453612 OMA.Helpers_mo_453612 in
theorem OMA.solution : type_of% @OMA.S_mo_453612.main := by
  intro 𝒜 _ _ ℬ _ _ hproj 𝒟 _ _ _ _
  have : ∀ F : ℬ.FullSubcategory ⥤+ 𝒟, (incl ℬ).HasPointwiseLeftKanExtension F.obj :=
    fun F Y => hasColimit ℬ hproj F.obj Y
  let Lobj : (ℬ.FullSubcategory ⥤+ 𝒟) → ((presented ℬ).FullSubcategory ⥤+ 𝒟) := fun F =>
    ⟨(incl ℬ).pointwiseLeftKanExtension F.obj, additive_lan ℬ hproj F.obj⟩
  let e : ∀ F G, (Lobj F ⟶ G) ≃ (F ⟶ (restriction ℬ 𝒟).obj G) := fun F G =>
    (InducedCategory.homEquiv.trans
      (((incl ℬ).pointwiseLeftKanExtension F.obj).homEquivOfIsLeftKanExtension
        ((incl ℬ).pointwiseLeftKanExtensionUnit F.obj) G.obj)).trans
      InducedCategory.homEquiv.symm
  exact ⟨_, ⟨Adjunction.adjunctionOfEquivLeft e (by
    intro F G G' g h
    ext X
    change (Functor.pointwiseLeftKanExtensionUnit (incl ℬ) F.obj).app X ≫
        (h ≫ g).hom.app ((incl ℬ).obj X) =
      ((Functor.pointwiseLeftKanExtensionUnit (incl ℬ) F.obj).app X ≫
        h.hom.app ((incl ℬ).obj X)) ≫ g.hom.app ((incl ℬ).obj X)
    exact (Category.assoc _ _ _).symm)⟩⟩
