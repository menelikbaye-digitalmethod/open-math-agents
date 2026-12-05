import Mathlib

/-! # Flatness and intersection of fibers
Source: https://mathoverflow.net/questions/201589

The proposed generic-disjointness implication, restricted to finite morphisms over
 the smooth irreducible complex affine line. This subclass suffices to refute it.
Write R = ℂ[t]. A finite R-algebra gives a proper morphism of noetherian
schemes. The injective structure maps, together with finiteness, give surjectivity
on spectra. The ideals define the two closed subschemes; I ∩ J = 0 says their
scheme-theoretic union is the whole scheme. Their intersection has ring A/(I+J).
The last hypothesis says the generic intersection is empty: a nonzero element
of R becomes zero in A/(I+J), so its localization over ℂ(t) is the zero ring.
Conversely, if that localization is zero, some nonzero element of R kills 1.
-/
namespace OMA.S_mo_201589

theorem main :
    ∀ (A : Type) [CommRing A] [Algebra (Polynomial ℂ) A]
      [Module.Finite (Polynomial ℂ) A] [Module.Flat (Polynomial ℂ) A]
      (I J : Ideal A),
      Function.Injective (algebraMap (Polynomial ℂ) A) → I ⊓ J = ⊥ →
      Function.Injective (algebraMap (Polynomial ℂ) (A ⧸ I)) →
      Function.Injective (algebraMap (Polynomial ℂ) (A ⧸ J)) →
      Module.Flat (Polynomial ℂ) (A ⧸ I) → Module.Flat (Polynomial ℂ) (A ⧸ J) →
      (∃ r : Polynomial ℂ, r ≠ 0 ∧ algebraMap (Polynomial ℂ) A r ∈ I ⊔ J) →
      Module.Flat (Polynomial ℂ) (A ⧸ (I ⊔ J)) := by sorry

end OMA.S_mo_201589
