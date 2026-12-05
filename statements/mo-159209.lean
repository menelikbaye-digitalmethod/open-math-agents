import Mathlib

/-!
# Endomorphism algebras of the factors of a product ring

Source: https://mathoverflow.net/questions/159209
Credit: @harryxo

The source asks for examples of dualizable objects with Morita-nontrivial endomorphism
algebras and proposes the two factors of a product of commutative rings. The assertion
states that both proposed examples work for arbitrary nonzero commutative factors.

Formalization notes
* A factor is a module over the product ring via the corresponding projection.
* In modules over a commutative ring, dualizable objects are exactly the finite
  projective modules. Their endomorphism algebras are `Module.End`.
* Morita equivalence over the base ring is expressed by Mathlib's linear equivalence
  of module categories. The unit algebra is the base ring. A disproof would show
  that at least one proposed factor fails to provide such an example.
-/

namespace OMA.S_mo_159209

universe u

/-- The projected factor is dualizable and has a Morita-nontrivial endomorphism algebra. -/
def IsExample {R S : Type u} [CommRing R] [CommRing S] (projection : R →+* S) : Prop :=
  letI : Algebra R S := projection.toAlgebra
  Module.Finite R S ∧ Module.Projective R S ∧
    ¬ IsMoritaEquivalent R R (Module.End R S)

theorem main : ∀ (S T : Type u) [CommRing S] [CommRing T] [Nontrivial S] [Nontrivial T],
    IsExample (RingHom.fst S T) ∧ IsExample (RingHom.snd S T) := by
  sorry

end OMA.S_mo_159209
