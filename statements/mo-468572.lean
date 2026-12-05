import Mathlib

/-!
# Characters and maximal ideals of a commutative complex Banach algebra

Source: https://mathoverflow.net/questions/468572
Credit: @marcusbuffett
-/

namespace OMA.S_mo_468572

open WeakDual

theorem main :
    ∀ (A : Type*) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    (∀ x : A, ∀ z : ℂ, z ∈ spectrum ℂ x ↔ ∃ φ : A →ₐ[ℂ] ℂ, φ x = z) ∧
    (∀ I : Ideal A, I.IsMaximal ↔ ∃! φ : characterSpace ℂ A, RingHom.ker φ = I) := by
  sorry

end OMA.S_mo_468572
