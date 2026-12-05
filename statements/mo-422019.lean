import Mathlib

/-!
# A category with two notions of weak equivalence?

Source: https://mathoverflow.net/questions/422019
Credit: @marcusbuffett
-/

namespace OMA.S_mo_422019

open scoped BigOperators

open CategoryTheory

/-- A homotopical class contains identities and satisfies two-out-of-six,
as in the definition of a homotopical category. -/
def IsHomotopical {C : Type*} [Category C] (W : MorphismProperty C) : Prop :=
  (∀ X : C, W (𝟙 X)) ∧ ∀ {X₀ X₁ X₂ X₃ : C}
    (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (h : X₂ ⟶ X₃),
    W (f ≫ g) → W (g ≫ h) → W f ∧ W g ∧ W h ∧ W (f ≫ g ≫ h)

/-- The two classes jointly generate a least homotopical class. -/
theorem main : ∀ {C : Type*} [Category C] (W₁ W₂ : MorphismProperty C),
    ¬ W₁ ≤ W₂ → ¬ W₂ ≤ W₁ →
    IsHomotopical W₁ → IsHomotopical W₂ →
    ∃ W : MorphismProperty C, IsHomotopical W ∧ W₁ ≤ W ∧ W₂ ≤ W ∧
      ∀ V : MorphismProperty C, IsHomotopical V → W₁ ≤ V → W₂ ≤ V → W ≤ V := by
  sorry

end OMA.S_mo_422019
