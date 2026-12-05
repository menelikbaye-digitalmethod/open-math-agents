import Mathlib

/-!
# Étale endomorphism of GLₙ surjective over an algebraic closure

Source: https://mathoverflow.net/questions/335187

Let k be separably closed and let φ be an étale endomorphism of the variety GLₙ over k.
If φ is surjective on points over an algebraic closure of k, is it surjective on k-points?

Formalization notes:
* The coordinate ring of GLₙ is the ring of polynomials in the n² matrix entries
  localized at the determinant of the generic matrix.
* A variety endomorphism over k is represented contravariantly by its coordinate
  k-algebra endomorphism f. Étaleness is imposed on this ring map.
* Points over an extension L are k-algebra maps from the coordinate ring to L.
  The determinant is invertible in the coordinate ring, so these maps give
  exactly the invertible matrices over L. The action on points is precomposition by f.

The theorem states the implication from surjectivity over the algebraic closure
to surjectivity over k. A disproof would exhibit an étale endomorphism satisfying
the first surjectivity condition and missing a k-point.
-/

namespace OMA.S_mo_335187

noncomputable abbrev CoordinateRing (k : Type*) [Field k] (n : ℕ) :=
  Localization.Away (Matrix.det (fun i j : Fin n => MvPolynomial.X (R := k) (i, j)))

theorem main : ∀ (k : Type*) [Field k] [IsSepClosed k] (n : ℕ)
    (f : CoordinateRing k n →ₐ[k] CoordinateRing k n), f.toRingHom.Etale →
    Function.Surjective (fun x : CoordinateRing k n →ₐ[k] AlgebraicClosure k => x.comp f) →
      Function.Surjective (fun x : CoordinateRing k n →ₐ[k] k => x.comp f) := by
  sorry

end OMA.S_mo_335187
