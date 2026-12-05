import Mathlib
/-! # What is the nature of the zero locus of a section of a coherent sheaf?
https://mathoverflow.net/questions/53097

Affine scheme formulation: the fiber of a finite module at p is the localization
of M/pM at the complement of p. -/
namespace OMA.S_mo_53097
def zeros {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (s : M) : Set (PrimeSpectrum R) :=
  {p | ∃ a : R, a ∉ p.asIdeal ∧ a • s ∈ p.asIdeal • (⊤ : Submodule R M)}
theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsTorsionFree R M]
    (s : M), IsClosed (zeros (R := R) s) := by sorry
end OMA.S_mo_53097
