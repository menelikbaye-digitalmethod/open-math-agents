import Mathlib

namespace OMA.S_mo_348099

open CategoryTheory

universe v u

/-- The criterion uses only the two idempotents and the given morphism.
It therefore applies to any choices of splittings. -/
theorem main : ∀ {C : Type u} [Category.{v} C] {A₁ A₂ B₁ B₂ : C}
    (e₁ : A₁ ⟶ A₁) (e₂ : A₂ ⟶ A₂) (f : A₁ ⟶ A₂)
    (r₁ : A₁ ⟶ B₁) (s₁ : B₁ ⟶ A₁) (r₂ : A₂ ⟶ B₂) (s₂ : B₂ ⟶ A₂),
    e₁ ≫ f = f ≫ e₂ → r₁ ≫ s₁ = e₁ → s₁ ≫ r₁ = 𝟙 B₁ →
    r₂ ≫ s₂ = e₂ → s₂ ≫ r₂ = 𝟙 B₂ →
    (IsIso (s₁ ≫ f ≫ r₂) ↔ ∃ g : A₂ ⟶ A₁, f ≫ g = e₁ ∧ g ≫ f = e₂) := by sorry

end OMA.S_mo_348099
