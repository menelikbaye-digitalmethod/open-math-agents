import Mathlib

/-!
# Is every Noetherian connected ring a quotient of a Noetherian domain?

Source: https://mathoverflow.net/questions/176296
Credit: @petepp2

Geometrically: can every Noetherian connected affine scheme be realized as a closed subscheme of a
Noetherian integral affine scheme? The poser makes the mild regularity assumption that the ring is
reduced.

We state the positive answer for reduced rings: every nonzero reduced Noetherian commutative ring
`R` without non-trivial idempotents (i.e. with connected spectrum) is the image of a surjective
ring homomorphism from a Noetherian domain.
-/

namespace OMA.S_mo_176296

/-- MathOverflow 176296 (reduced case): every connected reduced Noetherian ring is a quotient of a
Noetherian domain. -/
theorem main : ∀ (R : Type) [CommRing R], IsNoetherianRing R → IsReduced R → Nontrivial R →
    (∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) →
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsNoetherianRing D) (f : D →+* R),
      Function.Surjective f := by
  sorry

end OMA.S_mo_176296
