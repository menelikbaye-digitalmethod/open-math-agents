import Mathlib

/-!
# Hulls of non-closed prime ideals

Source: https://mathoverflow.net/questions/261855
Credit: @Whamp

The hull is the set of characters that vanish on the ideal, with the Gelfand topology.
-/

namespace OMA.S_mo_261855

theorem main : ∀ (A : Type*) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (P : Ideal A), P.IsPrime → ¬ IsClosed (P : Set A) →
    IsConnected {φ : WeakDual.characterSpace ℂ A | ∀ x ∈ P, φ x = 0} := by
  sorry

end OMA.S_mo_261855
