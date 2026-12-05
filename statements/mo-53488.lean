import Mathlib

/-! # Algebraic local charts
https://mathoverflow.net/questions/53488
-/
namespace OMA.S_mo_53488

theorem main : ∀ (R : Type*) [CommRing R] (p : PrimeSpectrum R),
    (∀ U : Set (PrimeSpectrum R), IsOpen U → p ∈ U → ∃ f : R,
      p ∈ PrimeSpectrum.basicOpen f ∧ (PrimeSpectrum.basicOpen f : Set _) ⊆ U ∧
      Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away f))) = PrimeSpectrum.basicOpen f) ∧
    (Set.range (PrimeSpectrum.comap (algebraMap R (Localization.AtPrime p.asIdeal))) =
      {q | ∀ U : Set (PrimeSpectrum R), IsOpen U → p ∈ U → q ∈ U}) ∧
    (let A := Localization.AtPrime p.asIdeal; let m := IsLocalRing.maximalIdeal A;
     m.FG → IsAdicComplete m (AdicCompletion m A)) := by sorry

end OMA.S_mo_53488
