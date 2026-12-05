import Mathlib

namespace OMA.S_mo_75529

open scoped TensorProduct

/-- Over an Artinian local base this is the residue field degree of the local factor. -/
noncomputable def residueDegree (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing B] : ℕ∞ :=
  Module.length A (IsLocalRing.ResidueField B)

theorem main :
    ∀ (R S T : Type*) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
      [Algebra R S] [FiniteDimensional (FractionRing R) ((FractionRing R) ⊗[R] S)]
      [CommRing T] [IsNoetherianRing T] [Algebra R T] [Module.Flat R T]
      (p : PrimeSpectrum T), p.asIdeal ∈ minimalPrimes T →
      let A := Localization.AtPrime p.asIdeal
      let B := A ⊗[R] S
      (∃ e : FractionRing R →ₐ[R] A,
        letI := e.toRingHom.toAlgebra
        Nonempty (A ⊗[T] (T ⊗[R] S) ≃ₐ[A] A ⊗[FractionRing R] ((FractionRing R) ⊗[R] S))) ∧
      (Module.finrank (FractionRing R) ((FractionRing R) ⊗[R] S) : ℕ∞) * Module.length A A =
        ∑ᶠ q : PrimeSpectrum B,
          let U := Localization.AtPrime q.asIdeal
          Module.length U U * residueDegree A U := by
  sorry

end OMA.S_mo_75529
