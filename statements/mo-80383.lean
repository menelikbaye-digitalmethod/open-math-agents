import Mathlib
/-! # The role of "minimal" minimal primes
https://mathoverflow.net/questions/80383

A dimension-drop criterion: the closed locus V(I) still has a chain of full dimension iff I lies in a top-dimensional minimal prime. -/
namespace OMA.S_mo_80383
theorem main : ∀ {R : Type*} [CommRing R] (n : ℕ),
 (∃ c : Fin (n+1) → PrimeSpectrum R, StrictMono c) →
 (¬ ∃ c : Fin (n+2) → PrimeSpectrum R, StrictMono c) → ∀ I : Ideal R,
 (∃ c : Fin (n+1) → PrimeSpectrum R, StrictMono c ∧ ∀ i, I ≤ (c i).asIdeal) ↔
 ∃ P : PrimeSpectrum R, Minimal (fun _ : PrimeSpectrum R => True) P ∧ I ≤ P.asIdeal ∧
 ∃ c : Fin (n+1) → PrimeSpectrum R, StrictMono c ∧ c 0 = P := by sorry
end OMA.S_mo_80383
