import Mathlib

/-! # Open Morphism of Schemes
Source: https://mathoverflow.net/questions/330111

A ring-theoretic sufficient criterion for openness is flatness together with
finite presentation as an algebra. In particular a finite projective algebra
(the affine ring-theoretic formulation of finite locally free) has open spectrum map.
-/
namespace OMA.S_mo_330111

theorem main :
    (∀ (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
      [Module.Flat R A] [Algebra.FinitePresentation R A],
      IsOpenMap (PrimeSpectrum.comap (algebraMap R A))) ∧
    (∀ (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
      [Module.Finite R A] [Module.Projective R A],
      IsOpenMap (PrimeSpectrum.comap (algebraMap R A))) := by
  sorry

end OMA.S_mo_330111
