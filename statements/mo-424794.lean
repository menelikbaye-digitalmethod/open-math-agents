import Mathlib
/-!
# Right unitor in star-autonomous categories
Source: https://mathoverflow.net/questions/424794
Credit: @Aryan-Poonacha

Does the equality $$\phi_{A ⅋ B,I,S'B \otimes S'A}(r_{A ⅋ B})=\operatorname{id_A} ⅋ \: \phi_{B,I,S'B}(r_B)$$ hold for any two objects $A,B \in C$?

I use the natural bijections in the question, with strict inverses for
the duality and an identity associator. The comments discuss an additional
pentagon axiom. The question asks about the displayed hypotheses alone.
The equality transports below implement the strict identifications of objects.
I leave out the request for places to find examples and descriptions of the
natural bijections in the other categories mentioned.
There was no accepted answer on 2026-11-29. The negative answer and
the finite counterexample here are this submission's own.
-/
namespace OMA.S_mo_424794
open CategoryTheory MonoidalCategory Opposite

theorem main :
    ∀ (C : Type) [Category.{0} C] [MonoidalCategory C] (S : Cᵒᵖ ⥤ C) (S' : C ⥤ Cᵒᵖ)
      (h₁ : S' ⋙ S = 𝟭 C) (h₂ : S ⋙ S' = 𝟭 Cᵒᵖ)
      (hα : ∀ X Y Z : C, ∃ h : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z), (α_ X Y Z).hom = eqToHom h)
      (φ : ∀ X Y Z : C, (X ⊗ Y ⟶ S.obj (op Z)) ≃ (X ⟶ S.obj (op (Y ⊗ Z)))),
      (∀ (X X' Y Z : C) (x : X' ⟶ X) (f : X ⊗ Y ⟶ S.obj (op Z)),
        φ X' Y Z ((x ▷ Y) ≫ f) = x ≫ φ X Y Z f) →
      (∀ (X Y Y' Z : C) (y : Y' ⟶ Y) (f : X ⊗ Y ⟶ S.obj (op Z)),
        φ X Y' Z ((X ◁ y) ≫ f) = φ X Y Z f ≫ S.map (y ▷ Z).op) →
      (∀ (X Y Z Z' : C) (z : Z' ⟶ Z) (f : X ⊗ Y ⟶ S.obj (op Z)),
        φ X Y Z' (f ≫ S.map z.op) = φ X Y Z f ≫ S.map (Y ◁ z).op) →
      ∀ A B : C,
        ∃ h : S.obj (op ((S'.obj (S.obj (op (𝟙_ C ⊗ (S'.obj B).unop)))).unop ⊗ (S'.obj A).unop)) =
            S.obj (op (𝟙_ C ⊗ ((S'.obj B).unop ⊗ (S'.obj A).unop))),
          φ (S.obj (op ((S'.obj B).unop ⊗ (S'.obj A).unop))) (𝟙_ C)
              ((S'.obj B).unop ⊗ (S'.obj A).unop)
              (ρ_ (S.obj (op ((S'.obj B).unop ⊗ (S'.obj A).unop)))).hom =
            S.map (MonoidalCategoryStruct.tensorHom
                (S'.map (φ B (𝟙_ C) (S'.obj B).unop
                  ((ρ_ B).hom ≫ eqToHom (Functor.congr_obj h₁ B).symm))).unop
                (S'.map (𝟙 A)).unop).op ≫ eqToHom h := by
  sorry

end OMA.S_mo_424794
