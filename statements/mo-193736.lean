import Mathlib

/-!
# Universal property of categorical quotients

Source: https://mathoverflow.net/questions/193736
Credit: @marcusbuffett

Use the two arrows from the action diagram, namely projection and
action from G ×ₛ X to X in the category over S. A geometric orbit
relation says that two points are the projection and action of a
single point of G ×ₛ X. The test objects can be the spectra of
algebraically closed fields over S.
-/

open CategoryTheory

namespace OMA.S_mo_193736

def CategoricalQuotient {C : Type*} [Category C] {D X Y : C}
    (pr act : D ⟶ X) (π : X ⟶ Y) : Prop :=
  pr ≫ π = act ≫ π ∧
    ∀ (Z : C) (τ : X ⟶ Z), pr ≫ τ = act ≫ τ →
      ∃! u : Y ⟶ Z, π ≫ u = τ

def HasOrbitFibers {C : Type*} [Category C] {D X Y : C}
    (geometric : C → Prop) (pr act : D ⟶ X) (π : X ⟶ Y) : Prop :=
  ∀ (T : C), geometric T → ∀ x y : T ⟶ X,
    x ≫ π = y ≫ π ↔ ∃ a : T ⟶ D, a ≫ pr = x ∧ a ≫ act = y

theorem main : ∀ {C : Type*} [Category C] {D X Y Z : C}
    (geometric : C → Prop) (pr act : D ⟶ X) (π : X ⟶ Y) (τ : X ⟶ Z),
    CategoricalQuotient pr act π → CategoricalQuotient pr act τ →
    HasOrbitFibers geometric pr act τ →
      HasOrbitFibers geometric pr act π ∧ ∃! e : Y ≅ Z, π ≫ e.hom = τ := by
  sorry

end OMA.S_mo_193736
