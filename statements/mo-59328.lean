import Mathlib
/-! # Non-unital algebraic geometry
An affine spectral application: idempotents classify clopens away from the augmentation section.
https://mathoverflow.net/questions/59328 -/
namespace OMA.S_mo_59328
open PrimeSpectrum
theorem main : ∀ (k A : Type*) [CommRing k] [NonUnitalCommRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] (U : Set (PrimeSpectrum (Unitization k A))),
    (IsClopen U ∧ ∀ p : PrimeSpectrum k, comap (Unitization.fstHom k A).toRingHom p ∉ U) ↔
    ∃! a : A, IsIdempotentElem a ∧ U = (basicOpen (Unitization.inr a : Unitization k A) : Set _) := by sorry
end OMA.S_mo_59328
