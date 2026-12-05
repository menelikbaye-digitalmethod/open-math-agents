import Mathlib

/-! # Scheme of sections over a complete local ring
Source: https://mathoverflow.net/questions/137580
-/

open CategoryTheory AlgebraicGeometry
universe u
namespace OMA.S_mo_137580

/-- The functor-of-points pullback criterion: a section over `R[[π]]` belongs to
 the open scheme of sections exactly when its `n`th truncation does. -/
theorem main :
    ∀ (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]
      (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of (PowerSeries k)))
      (U : X.Opens) (n : ℕ), 0 < n →
      let b := Spec.map (CommRingCat.ofHom (PowerSeries.map (algebraMap k R)))
      let t := Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (Ideal.span ({(PowerSeries.X : PowerSeries R) ^ n} : Set (PowerSeries R)))))
      ∀ (s : Spec (CommRingCat.of (PowerSeries R)) ⟶ X),
        s ≫ f = b →
          ((∃! a : Spec (CommRingCat.of (PowerSeries R)) ⟶ (U : Scheme), a ≫ U.ι = s) ↔
            (∃! a : _ ⟶ (U : Scheme), a ≫ U.ι = t ≫ s)) := by sorry

end OMA.S_mo_137580
