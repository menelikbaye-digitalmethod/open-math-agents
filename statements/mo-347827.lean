import Mathlib

/-!
# Pullback of ideal sheaf under base change by completion of base ring

Source: https://mathoverflow.net/questions/347827

For a flat locally Noetherian scheme over a discrete valuation ring, an ideal sheaf on
the base change to the completion whose closed subscheme is supported in the closed
fiber is the pullback of its contraction.

Formalization notes
- The chosen uniformizer generates the maximal ideal of the discrete valuation ring.
- The completion is the adic completion for the principal ideal of that uniformizer.
- The closed fiber is the inverse image of the vanishing locus of the uniformizer in
  the spectrum of the completed ring.
- Ideal sheaf data represents the quasi-coherent ideals that define closed subschemes.
  For the affine projection, its ideal sheaf pushforward is contraction on affine
  opens, and its ideal sheaf pullback is the ideal defining the pulled-back subscheme.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_347827

universe u

theorem main : ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (t : R) (ht : Ideal.span {t} = IsLocalRing.maximalIdeal R)
    (Y : Scheme.{u}) [IsLocallyNoetherian Y] (f : Y ⟶ Spec (CommRingCat.of R))
    [Flat f],
    let J : Ideal R := Ideal.span {t}
    let Rhat := AdicCompletion J R
    let g := Spec.map (CommRingCat.ofHom (algebraMap R Rhat))
    let Yhat := pullback f g
    let π : Yhat ⟶ Y := pullback.fst f g
    let p : Yhat ⟶ Spec (CommRingCat.of Rhat) := pullback.snd f g
    ∀ I : Yhat.IdealSheafData,
      (I.support : Set Yhat) ⊆ p ⁻¹' PrimeSpectrum.zeroLocus {algebraMap R Rhat t} →
      (I.map π).comap π = I := by
  sorry

end OMA.S_mo_347827
