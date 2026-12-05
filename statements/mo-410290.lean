import Mathlib

/-!
# What algebraic condition corresponds to injectivity of a morphism of varieties?

Source: https://mathoverflow.net/questions/410290
Credit: @marcusbuffett
-/

open scoped TensorProduct

namespace OMA.S_mo_410290
 
universe u

/-- The morphism of complex affine varieties associated to B → A is injective
exactly when every difference between the two copies of an element of A is
nilpotent in the tensor square over B. The criterion tests injectivity on the
entire prime spectrum. -/
theorem main :
    ∀ (B A : Type u) [CommRing B] [CommRing A] [Algebra ℂ B] [Algebra ℂ A]
      [Algebra B A] [IsScalarTower ℂ B A]
      [Algebra.FiniteType ℂ B] [Algebra.FiniteType ℂ A] [IsReduced A] [IsReduced B],
      Function.Injective (PrimeSpectrum.comap (algebraMap B A)) ↔
        ∀ a : A, IsNilpotent (a ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] a) := by
  sorry

end OMA.S_mo_410290
