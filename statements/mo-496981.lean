import Mathlib

/-! # Small gauge transformations in U(1) gauge theory
https://mathoverflow.net/questions/496981

The groupoid and its given canonical automorphism-group identifications are parameters;
in the application these are the Hermitian Picard groupoid and the identifications
with the smooth circle-valued gauge group. We retain all objects and specify the
arrows of a wide subgroupoid by a predicate closed under identity, composition,
and inverse. -/

namespace OMA.S_mo_496981
open CategoryTheory

theorem main :
    ∀ (C : Type*) [Groupoid C] (G : Type*) [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] (identify : ∀ X : C, Aut X ≃* G),
    ∃ P : ∀ X Y : C, (X ⟶ Y) → Prop,
      (∀ X, P X X (𝟙 X)) ∧
      (∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), P X Y f → P Y Z g → P X Z (f ≫ g)) ∧
      (∀ {X Y} (f : X ⟶ Y), P X Y f → P Y X (Groupoid.inv f)) ∧
      (∀ (X : C) (a : Aut X), P X X a.hom ↔ identify X a ∈ connectedComponent (1 : G)) := by
  sorry

end OMA.S_mo_496981
