import Mathlib

/-!
# Local Artinian ring as an algebra over its residue field

Source: https://mathoverflow.net/questions/495514
Credit: @Andyi955

Let `A` be a commutative equicharacteristic local Artinian ring with residue field `k`,
and let `σ, τ : k →+* A` be two ring-homomorphism sections of the residue map `A →+* k`.
Does there necessarily exist a ring automorphism `φ : A ≃+* A` such that `φ ∘ σ = τ`?

Note: the existence of a section `σ : k →+* A` already forces `A` to contain a field
(hence to be equicharacteristic). In the MathOverflow comments, the author confirmed
that `A` is assumed commutative.
-/

namespace OMA.S_mo_495514

theorem main :
    ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsArtinianRing A]
      (σ τ : IsLocalRing.ResidueField A →+* A),
      (IsLocalRing.residue A).comp σ = RingHom.id _ →
      (IsLocalRing.residue A).comp τ = RingHom.id _ →
      ∃ φ : A ≃+* A, (φ : A →+* A).comp σ = τ := by
  sorry

end OMA.S_mo_495514
