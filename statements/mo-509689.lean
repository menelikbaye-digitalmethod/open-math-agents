import Mathlib

/-!
# MathOverflow 509689

Source: https://mathoverflow.net/questions/509689

Following Freyd, a presheaf `P : Aᵒᵖ ⥤ Type` is petty if it is a regular
quotient of a coproduct of representables, and lucid if it is petty and
the equalizer of any parallel pair of maps from a petty presheaf into `P`
is again petty.

The category of petty presheaves is known (Lack–Tendas) to be the free
cocompletion under small colimits and large cointersections of regular
epimorphisms. The question is whether the assignment sending a
(possibly large) category `A` to its category of lucid presheaves is
likewise a free cocompletion under some class of weights.

A weight is a functor `J ⥤ Type`, and the corresponding weighted
colimit of `F : J ⥤ C` is the ordinary colimit of `π W ⋙ F` on the
category of elements of `W` (the unenriched convention of Mathlib's
weighted limits, dualised).
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_509689

universe v u

/-- A presheaf is petty if it is a regular quotient of a coproduct of
representable presheaves. -/
def IsPetty {A : Type u} [Category.{v} A] (P : Aᵒᵖ ⥤ Type v) : Prop :=
  ∃ (I : Type v) (As : I → A)
    (_ : HasCoproduct (fun i => yoneda.obj (As i)))
    (π : (∐ fun i => yoneda.obj (As i)) ⟶ P),
      Nonempty (RegularEpi π)

/-- A petty presheaf is lucid if equalizers of maps into it from petty
presheaves remain petty. -/
def IsLucid {A : Type u} [Category.{v} A] (P : Aᵒᵖ ⥤ Type v) : Prop :=
  IsPetty P ∧
    ∀ (Q : Aᵒᵖ ⥤ Type v) (φ ψ : Q ⟶ P),
      IsPetty Q →
        (∃ _ : HasEqualizer φ ψ, IsPetty (equalizer φ ψ))

/-- The full subcategory of lucid presheaves on `A`. -/
abbrev LucidPresheaf (A : Type u) [Category.{v} A] :=
  ObjectProperty.FullSubcategory (fun P : Aᵒᵖ ⥤ Type v => IsLucid P)

/-- A single unenriched weight: a shape category together with a
Type-valued functor on it. -/
structure Weight : Type (max (u + 1) (v + 1)) where
  Shape : Type u
  category : Category.{v} Shape
  functor : letI := category; Shape ⥤ Type v

/-- A class of unenriched weights. -/
structure WeightClass : Type (max (u + 1) (v + 1)) where
  Index : Type u
  weight : Index → Weight.{v, u}

/-- The `W`-weighted colimit of `F` exists if the ordinary colimit of
`F` over the category of elements of `W` exists. -/
def HasWeightedColimit {J : Type u} [Category.{v} J]
    {C : Type*} [Category* C] (W : J ⥤ Type v) (F : J ⥤ C) : Prop :=
  HasColimit (CategoryOfElements.π W ⋙ F)

/-- A category has all colimits weighted by weights in the class `Φ`. -/
def HasWeightedColimitsOfClass {C : Type*} [Category* C]
    (Φ : WeightClass.{v, u}) : Prop :=
  ∀ (i : Φ.Index),
    letI := (Φ.weight i).category
    ∀ F : (Φ.weight i).Shape ⥤ C, HasWeightedColimit (Φ.weight i).functor F

/-- `C` is a free `Φ`-cocompletion of `A` along `L` if it has `Φ`-weighted
colimits and is 2-universal among such categories. -/
def IsFreeCocompletion {C : Type*} [Category* C] (Φ : WeightClass.{v, u})
    {A : Type*} [Category* A] (L : A ⥤ C) : Prop :=
  HasWeightedColimitsOfClass (C := C) Φ ∧
    ∀ {D : Type*} [Category* D],
      HasWeightedColimitsOfClass (C := D) Φ →
        ∀ (F : A ⥤ D),
          ∃ (F' : C ⥤ D) (_ : L ⋙ F' ≅ F),
            (∀ (i : Φ.Index),
              letI := (Φ.weight i).category
              ∀ (G : (Φ.weight i).Shape ⥤ C),
                PreservesColimit (CategoryOfElements.π (Φ.weight i).functor ⋙ G) F') ∧
            ∀ (F'' : C ⥤ D) (_ : L ⋙ F'' ≅ F),
              (∀ (i : Φ.Index),
                letI := (Φ.weight i).category
                ∀ (G : (Φ.weight i).Shape ⥤ C),
                  PreservesColimit (CategoryOfElements.π (Φ.weight i).functor ⋙ G) F'') →
              Nonempty (F' ≅ F'')

/-- Does the assignment `A ↦ LucidPresheaf A` exhibit a free cocompletion
under some class of weights? -/
theorem main :
    ∃ (Φ : WeightClass.{v, u}),
      ∀ (A : Type u) [Category.{v} A],
        ∃ L : A ⥤ LucidPresheaf A, IsFreeCocompletion Φ L := by
  sorry

end OMA.S_mo_509689
