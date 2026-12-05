import Mathlib

/-!
# Sifted colimits in finite direct categories

Source: https://mathoverflow.net/questions/509886/sifted-colimits-in-walking-finite-structure-categories
Published answer: https://mathoverflow.net/a/518120

A finite category here has finitely many objects and finite hom sets. Directness
means it has a natural-number degree function strictly increased by every
nonidentity morphism. The hypotheses state this separately for morphisms between
distinct objects and endomorphisms. The conclusion covers all small sifted diagrams.
-/

namespace OMA.S_mo_509886

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

theorem main : ∀ (C : Type u) [Category.{v} C] [Finite C],
    (∀ X Y : C, Finite (X ⟶ Y)) →
    ∀ (rank : C → ℕ),
      (∀ ⦃X Y : C⦄, (X ⟶ Y) → X ≠ Y → rank X < rank Y) →
      (∀ X : C, ∀ f : X ⟶ X, f = 𝟙 X) →
      ∀ (J : Type u') [Category.{v'} J] [IsSifted J] (F : J ⥤ C), HasColimit F := by
  sorry

end OMA.S_mo_509886
