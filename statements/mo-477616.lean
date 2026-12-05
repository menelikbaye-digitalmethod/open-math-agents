import Mathlib

/-!
# Splitting of counit-trace map for ℓ-adic sheaf ℚₗ
Source: https://mathoverflow.net/questions/477616

The categorical core of the question is formalized: in a ℚ-linear
preadditive category, a morphism whose composite with a retraction is a
nonzero scalar multiple of the identity is split mono. Applied to the
adjunction unit and trace (whose composite is multiplication by the degree),
this gives the asserted splitting.
-/

namespace OMA.S_mo_477616

open CategoryTheory

theorem main :
    ∀ {C : Type*} [Category C] [Preadditive C] [Linear ℚ C]
      {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) (d : ℚ),
      d ≠ 0 → f ≫ g = d • 𝟙 X → IsSplitMono f := by
  sorry

end OMA.S_mo_477616
