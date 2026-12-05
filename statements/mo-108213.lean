import Mathlib
/-! # The multiplicative system in a symmetric monoidal category
https://mathoverflow.net/questions/108213

A sufficient compatibility condition: each denominator object X has a candidate inverse Y and a comparison X ⊗ Y → 1 whose left whiskering by X belongs to the arrow system. Localize at the monoidal closure of the arrows and comparisons.
-/
namespace OMA.S_mo_108213
open CategoryTheory MonoidalCategory
universe u v
structure System (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  objects : Set C
  unit_mem : 𝟙_ C ∈ objects
  tensor_mem : ∀ {X Y}, X ∈ objects → Y ∈ objects → X ⊗ Y ∈ objects
  arrows : MorphismProperty C
  mult : arrows.IsMonoidal
  partner : objects → C
  compare : ∀ X : objects, X.val ⊗ partner X ⟶ 𝟙_ C
  compatible : ∀ X : objects, arrows (X.val ◁ compare X)

def Inv {D : Type*} [Category* D] [MonoidalCategory D] (A : D) : Prop := ∃ B : D, Nonempty (A ⊗ B ≅ 𝟙_ D) ∧ Nonempty (B ⊗ A ≅ 𝟙_ D)

theorem main : ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (S : System C), ∃ W : MorphismProperty C, ∃ _ : W.IsMonoidal,
  S.arrows ≤ W ∧ (∀ X, W (S.compare X)) ∧
  (∀ (D : Type u) [Category.{max u v} D] [MonoidalCategory D] [SymmetricCategory D] (F : C ⥤ D) [F.Monoidal],
    W.IsInvertedBy F ↔ S.arrows.IsInvertedBy F ∧ ∀ X : S.objects, Inv (F.obj X.val)) ∧
  ∃ (D : Type u) (_ : Category.{max u v} D) (_ : MonoidalCategory D) (L : C ⥤ D), L.IsLocalization W ∧ Nonempty L.Monoidal ∧ ∀ X : S.objects, Inv (L.obj X.val) := by sorry
end OMA.S_mo_108213
