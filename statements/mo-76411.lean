import Mathlib
/-! # Algebraic degeneration at a boundary divisor
https://mathoverflow.net/questions/76411

Work in an affine neighbourhood of the generic point of a boundary component.
The local ring there is a DVR (as for a prime divisor on a normal variety).
-/
namespace OMA.S_mo_76411
open IsLocalRing
def HasOrders (R : Type) [CommRing R] [IsDomain R] : Prop := ∀ (π : R), Irreducible π → ∀ (f : FractionRing R), f ≠ 0 →
      ∃! n : ℤ, ∃ u : Rˣ, f = algebraMap R (FractionRing R) (u : R) * (algebraMap R (FractionRing R) π) ^ n
 theorem main : ∀ (A : Type) [CommRing A] [IsDomain A]
    (U : Set (PrimeSpectrum A)) (_ : IsOpen U) (p : PrimeSpectrum A),
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ U → p ∉ U →
    ∀ [IsDiscreteValuationRing (Localization.AtPrime p.asIdeal)],
    let R := Localization.AtPrime p.asIdeal
    let φ := PrimeSpectrum.comap (algebraMap A R)
    φ ⟨⊥, Ideal.isPrime_bot⟩ ∈ U ∧ φ ⟨maximalIdeal R, inferInstance⟩ = p ∧ HasOrders R := by sorry
end OMA.S_mo_76411
