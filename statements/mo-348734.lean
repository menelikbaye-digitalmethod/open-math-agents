import Mathlib

/-!
# Extensions of primes to the completion are irreducible when Spec of the completion is bijective

Source: https://mathoverflow.net/questions/348734
Credit: Sudharsan Rajendiran

Let `(R, 𝔪)` be a Noetherian local ring with `𝔪`-adic completion `R̂`. The asker is trying to prove
(and so expects) that if the natural map `Spec R̂ → Spec R` is bijective, then for every prime
`𝔭` of `R` the extended ideal `𝔭 R̂` is an irreducible ideal of `R̂`. The question has no answer;
we state the claim the asker is trying to prove.

Conventions:
* `R̂` is Mathlib's `AdicCompletion (IsLocalRing.maximalIdeal R) R` with its `R`-algebra structure;
  the natural map on spectra is `PrimeSpectrum.comap` of `algebraMap R R̂`.
* An ideal `I` is irreducible if it is proper and `I = J ⊓ K` implies `I = J` or `I = K`
  (the usual notion from primary decomposition).
* `𝔭 R̂` is `Ideal.map (algebraMap R R̂) 𝔭`.
-/

namespace OMA.S_mo_348734

/-- An ideal is irreducible if it is proper and not the intersection of two strictly larger
ideals. -/
def IsIrreducibleIdeal {A : Type*} [CommRing A] (I : Ideal A) : Prop :=
  I ≠ ⊤ ∧ ∀ J K : Ideal A, I = J ⊓ K → I = J ∨ I = K

/-- MathOverflow 348734: if `Spec R̂ → Spec R` is bijective then every `𝔭 R̂` is irreducible. -/
theorem main : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
    Function.Bijective
        (PrimeSpectrum.comap
          (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R))) →
      ∀ 𝔭 : Ideal R, 𝔭.IsPrime →
        IsIrreducibleIdeal
          (Ideal.map (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R)) 𝔭) := by
  sorry

end OMA.S_mo_348734
