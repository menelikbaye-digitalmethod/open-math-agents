import Mathlib

/-! # Measuring contact between algebraic varieties
https://mathoverflow.net/questions/105250

In the local ring of the ambient three-space at the point of contact, smooth
surface equations have nonzero linear parts. On the first surface the point
ideal is the image of the ambient maximal ideal. The following computes every
threshold of the order of the restricted second equation, without coordinates
on the surface. This numerical measure need not classify the singularity.
-/
namespace OMA.S_mo_105250

theorem main : ∀ {R : Type*} [CommRing R] [IsLocalRing R] [IsRegularLocalRing R],
    ringKrullDim R = 3 → ∀ F G : R,
    F ∈ IsLocalRing.maximalIdeal R → G ∈ IsLocalRing.maximalIdeal R →
    F ∉ IsLocalRing.maximalIdeal R ^ 2 → G ∉ IsLocalRing.maximalIdeal R ^ 2 →
    ∀ k : ℕ,
    let I := Ideal.span ({F} : Set R)
    let q := Ideal.Quotient.mk I
    q G ∈ ((IsLocalRing.maximalIdeal R).map q) ^ k ↔
      G ∈ I ⊔ IsLocalRing.maximalIdeal R ^ k := by sorry

end OMA.S_mo_105250
