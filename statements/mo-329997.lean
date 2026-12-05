import Mathlib

/-!
# Affine open with irreducible complement
Source: https://mathoverflow.net/questions/329997

One sufficient condition: X is affine with factorial coordinate ring that is not a field.
-/

open AlgebraicGeometry
namespace OMA.S_mo_329997

theorem main : ∀ (R : CommRingCat) [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R], ¬ IsField R → ∃ U : (Spec R).Opens, IsAffineOpen U ∧ (U : Set (Spec R)).Nonempty ∧ IsIrreducible (U : Set (Spec R))ᶜ := by sorry

end OMA.S_mo_329997
