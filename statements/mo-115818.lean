import Mathlib

/-! # About symmetry, braids, and pseudo-functors.
https://mathoverflow.net/questions/115818
-/
namespace OMA.S_mo_115818
open CategoryTheory MonoidalCategory

/-- Are the unit and composition constraints of a unitary composition-reversing
pseudofunctor fixing all arrows and cells equivalent to the braiding axioms? -/
theorem main : ∀ (C : Type) [Category.{0} C] [MonoidalCategory C]
    (q : ∀ X Y : C, X ⊗ Y ≅ Y ⊗ X),
    ((∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
       (f ⊗ₘ g) ≫ (q X' Y').hom = (q X Y).hom ≫ (g ⊗ₘ f)) ∧
     (∀ X, (q X (𝟙_ C)).hom ≫ (λ_ X).hom = (ρ_ X).hom) ∧
     (∀ X, (q (𝟙_ C) X).hom ≫ (ρ_ X).hom = (λ_ X).hom) ∧
     (∀ X Y Z, (q (X ⊗ Y) Z).hom ≫ Z ◁ (q X Y).hom =
       (α_ X Y Z).hom ≫ (q X (Y ⊗ Z)).hom ≫ (q Y Z).hom ▷ X ≫ (α_ Z Y X).hom)) ↔
    ∃ b : BraidedCategory C, b.braiding = q := by sorry

end OMA.S_mo_115818
