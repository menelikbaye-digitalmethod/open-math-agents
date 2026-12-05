import Mathlib

/-! Source: A. C. Biller, https://mathoverflow.net/questions/365781 (CC BY-SA).
Points of the prime spectrum index a family of distinct prime ideals. An
exception is witnessed by an element of all the other primes outside this one. -/

namespace OMA.S_mo_365781

def exceptions {R : Type*} [CommRing R] (s : Set (PrimeSpectrum R)) : Set (PrimeSpectrum R) :=
  {p | p ∈ s ∧ ∃ f : R, f ∉ p.asIdeal ∧ ∀ q ∈ s, q ≠ p → f ∈ q.asIdeal}

theorem main : ∀ (R : Type*) [CommRing R],
    (∀ s : Set (PrimeSpectrum R), s.Infinite → (exceptions s).Finite) ↔
      ∀ t : Set (PrimeSpectrum R), IsDiscrete t → t.Finite := by sorry

end OMA.S_mo_365781
