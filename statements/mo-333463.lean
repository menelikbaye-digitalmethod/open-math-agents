import Mathlib

/-!
# Semisimplicity of the tensor identity in a multifusion category over an arbitary field

Source: https://mathoverflow.net/questions/333463
Credit: @marcusbuffett
-/

namespace OMA.S_mo_333463

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- Over an arbitrary field the endomorphism ring of the tensor unit is
commutative and semisimple. The assumptions isolate the properties of a
multifusion category used here, without a splitting assumption. -/
theorem main :
    ∀ (K : Type*) [Field K] (C : Type*) [Category C] [Abelian C]
      [Linear K C] [MonoidalCategory C] [Module.Finite K (End (𝟙_ C))]
      (n : ℕ) (S : Fin n → C) [HasBiproduct S] [∀ i, Simple (S i)],
      (𝟙_ C ≅ ⨁ S) →
      (∀ f g : End (𝟙_ C), f * g = g * f) ∧ IsSemisimpleRing (End (𝟙_ C)) := by sorry

end OMA.S_mo_333463
