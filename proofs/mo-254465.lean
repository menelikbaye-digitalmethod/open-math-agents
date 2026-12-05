import OMAStatements.S_mo_254465

open CategoryTheory

universe u

/-- Through the sheafification adjunction and Yoneda, `(a ∘ y).map f` is the image of `f` under
the unit `y Y ⟶ ι a y Y` at `X`. -/
theorem key254465 {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X Y : C}
    (f : X ⟶ Y) :
    yonedaEquiv ((sheafificationAdjunction J (Type u)).homEquiv _ _
        ((yoneda ⋙ presheafToSheaf J (Type u)).map f)) =
      (toSheafify J (yoneda.obj Y)).app (Opposite.op X) f := by
  rw [Adjunction.homEquiv_unit]
  change yonedaEquiv (toSheafify J (yoneda.obj X) ≫ sheafifyMap J (yoneda.map f)) = _
  rw [← toSheafify_naturality, yonedaEquiv_comp, yonedaEquiv_yoneda_map]

theorem bij254465 {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X Y : C) :
    Function.Bijective ((yoneda ⋙ presheafToSheaf J (Type u)).map : (X ⟶ Y) → _) ↔
      Function.Bijective ((toSheafify J (yoneda.obj Y)).app (Opposite.op X)) := by
  let e := (sheafificationAdjunction J (Type u)).homEquiv (yoneda.obj X)
    ((presheafToSheaf J (Type u)).obj (yoneda.obj Y)) |>.trans yonedaEquiv
  have h : (⇑(ConcreteCategory.hom ((toSheafify J (yoneda.obj Y)).app (Opposite.op X))) :
      (X ⟶ Y) → ((sheafToPresheaf J (Type u)).obj
        ((presheafToSheaf J (Type u)).obj (yoneda.obj Y))).obj (Opposite.op X)) =
      ⇑e ∘ (yoneda ⋙ presheafToSheaf J (Type u)).map :=
    funext fun f => (key254465 J f).symm
  change _ ↔ Function.Bijective (⇑(ConcreteCategory.hom
    ((toSheafify J (yoneda.obj Y)).app (Opposite.op X))) :
      (X ⟶ Y) → ((sheafToPresheaf J (Type u)).obj
        ((presheafToSheaf J (Type u)).obj (yoneda.obj Y))).obj (Opposite.op X))
  rw [h, Equiv.comp_bijective]

theorem sheaf_iff254465 {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    (P : Cᵒᵖ ⥤ Type u) : Presieve.IsSheaf J P ↔ IsIso (toSheafify J P) := by
  rw [← isSheaf_iff_isSheaf_of_type]
  constructor
  · exact isIso_toSheafify J
  · intro h
    exact (Presheaf.isSheaf_of_iso_iff (asIso (toSheafify J P))).2
      ((presheafToSheaf J (Type u)).obj P).property

theorem sheaf_iff_bij254465 {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (Y : C) :
    Presieve.IsSheaf J (yoneda.obj Y) ↔
      ∀ X : C, Function.Bijective ((toSheafify J (yoneda.obj Y)).app (Opposite.op X)) := by
  rw [sheaf_iff254465, NatTrans.isIso_iff_isIso_app]
  constructor
  · intro h X
    exact (isIso_iff_bijective _).1 (h (Opposite.op X))
  · intro h X
    exact (isIso_iff_bijective _).2 (h X.unop)

theorem OMA.solution : type_of% @OMA.S_mo_254465.main := by
  intro C _ J
  constructor
  · intro h
    have hb := fun X Y => (bij254465 J X Y).2 ((sheaf_iff_bij254465 J Y).1 (h Y) X)
    exact ⟨⟨fun {X Y} => (hb X Y).2⟩, ⟨fun {X Y} => (hb X Y).1⟩⟩
  · rintro ⟨hF, hf⟩ Y
    refine (sheaf_iff_bij254465 J Y).2 fun X => (bij254465 J X Y).1 ⟨?_, ?_⟩
    · exact hf.map_injective
    · exact hF.map_surjective
