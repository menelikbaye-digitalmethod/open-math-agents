import Mathlib

/-!
# Pushouts in the category of categories and adjunctions

Source: https://mathoverflow.net/questions/155430

Let `𝒜` be the category whose objects are categories and whose morphisms from `C` to `D`
are adjunctions `F ⊣ G` with `F : C ⥤ D` and `G : D ⥤ C`. This file formalizes the negative
answer to the question of whether every span in `𝒜` has a pushout: there exists a span of
adjunctions between small categories admitting no pushout cocone (even weakly up to natural
isomorphism of left adjoints).
-/

namespace OMA.S_mo_155430

open CategoryTheory

/-- A morphism from `C` to `D` in the category of small categories and adjunctions:
a left adjoint `left : C ⥤ D`, a right adjoint `right : D ⥤ C`, and `adj : left ⊣ right`. -/
structure AdjHom (C D : Cat.{0, 0}) where
  /-- The left adjoint functor. -/
  left : C ⥤ D
  /-- The right adjoint functor. -/
  right : D ⥤ C
  /-- The adjunction `left ⊣ right`. -/
  adj : left ⊣ right

/-- Composition of adjunctions `(f.left ⊣ f.right)` and `(g.left ⊣ g.right)`. -/
def AdjHom.comp {A B C : Cat.{0, 0}} (f : AdjHom A B) (g : AdjHom B C) : AdjHom A C where
  left := f.left ⋙ g.left
  right := g.right ⋙ f.right
  adj := f.adj.comp g.adj

/-- Not every span in the category of small categories and adjunctions has a pushout. -/
theorem main :
    ∃ (A D₁ D₂ : Cat.{0, 0}) (f₁ : AdjHom A D₁) (f₂ : AdjHom A D₂),
      ¬ ∃ (P : Cat.{0, 0}) (h₁ : AdjHom D₁ P) (h₂ : AdjHom D₂ P),
        Nonempty (f₁.left ⋙ h₁.left ≅ f₂.left ⋙ h₂.left) ∧
          ∀ (Q : Cat.{0, 0}) (m₁ : AdjHom D₁ Q) (m₂ : AdjHom D₂ Q),
            f₁.comp m₁ = f₂.comp m₂ →
              ∃ u : AdjHom P Q,
                Nonempty (h₁.left ⋙ u.left ≅ m₁.left) ∧
                Nonempty (h₂.left ⋙ u.left ≅ m₂.left) := by
  sorry

end OMA.S_mo_155430
