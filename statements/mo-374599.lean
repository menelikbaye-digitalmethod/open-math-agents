import Mathlib
/-! # Associated primes and distinguished triangles
Source: https://mathoverflow.net/questions/374599

A commonly occurring sufficient situation is that the cohomology sequences are short exact, as for triangles with vanishing connecting maps. The following stronger formulation only needs injectivity on the left and exactness in the middle, and works even for unbounded complexes.
-/
namespace OMA.S_mo_374599
open CategoryTheory
abbrev C (R : Type) [CommRing R] := CochainComplex (ModuleCat R) ℤ
def ass (R : Type) [CommRing R] (X : C R) := ⋃ i : ℤ, associatedPrimes R (X.homology i)
theorem main : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (A B D : C R) (f : A ⟶ B) (g : B ⟶ D),
 (∀ i, Function.Injective (HomologicalComplex.homologyMap f i).hom) →
 (∀ i, Function.Exact (HomologicalComplex.homologyMap f i).hom (HomologicalComplex.homologyMap g i).hom) → ass R B ⊆ ass R A ∪ ass R D := by sorry
end OMA.S_mo_374599
