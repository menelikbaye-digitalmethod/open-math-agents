import Mathlib

/-! Source: https://mathoverflow.net/questions/136038 -/

namespace OMA.S_mo_136038

open AlgebraicGeometry CategoryTheory

/-- Does every finite flat degree-two morphism of noetherian integral schemes have an involution that is nontrivial at the generic point? -/
theorem main : ∀ (X Y : Scheme.{0}) [IsNoetherian X] [IsNoetherian Y] [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsFinite f] [Flat f], (∀ y, f.finrank y = 2) →
    ∃ σ : X ⟶ X, σ ≫ f = f ∧ σ ≫ σ = 𝟙 X ∧
      X.fromSpecStalk (genericPoint X) ≫ σ ≠ X.fromSpecStalk (genericPoint X) := by sorry

end OMA.S_mo_136038
