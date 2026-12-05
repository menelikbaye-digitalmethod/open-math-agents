import Mathlib
/-! # Conditions for an open mapping between spectra
Source: https://mathoverflow.net/questions/476999

An algebraic prime-ideal criterion, valid for every map from a Noetherian ring,
and in particular for the canonical map to its maximal-ideal-adic completion.
The condition says that membership of an element in every prime over a given
prime of the base is detected by containment of a finitely generated ideal.
-/
namespace OMA.S_mo_476999
 theorem main : ∀ (A B : Type) [CommRing A] [CommRing B] [IsNoetherianRing A]
    (f : A →+* B),
    IsOpenMap (PrimeSpectrum.comap f) ↔
      ∀ b : B, ∃ I : Ideal A, I.FG ∧ ∀ p : PrimeSpectrum A,
        I ≤ p.asIdeal ↔ ∀ q : PrimeSpectrum B,
          PrimeSpectrum.comap f q = p → b ∈ q.asIdeal := by sorry
end OMA.S_mo_476999
