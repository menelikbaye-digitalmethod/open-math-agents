import Mathlib

/-! Source: https://mathoverflow.net/questions/391557 -/

namespace OMA.S_mo_391557

open CategoryTheory CategoryTheory.Limits

/-- An object whose endomorphism ring has stable range one cancels from binary direct sums in a preadditive category. -/
theorem main : ∀ (C : Type*) [Category C] [Preadditive C] [HasBinaryBiproducts C] (X : C),
  (∀ (a p b : X ⟶ X), a ≫ p + b = 𝟙 X → ∃ q : X ⟶ X, IsIso (a + b ≫ q)) →
  ∀ (Y Z : C), Nonempty (X ⊞ Y ≅ X ⊞ Z) → Nonempty (Y ≅ Z) := by sorry

end OMA.S_mo_391557
