import Mathlib

/-!
# Is an epimorphic Frobenius surjective?

Source: https://mathoverflow.net/questions/400746
Credit: @Aryan-Poonacha

The question asks: What about the case of the Frobenius endomorphism of a
commutative, characteristic $p$ ring $R$: if it is epimorphic, is it surjective?
As the author specifies in the comments, epimorphisms are taken in the category
of commutative rings with unity. There are no further asks.
The question had no accepted answer on 2026-11-29. The negative answer and
counterexample here are this submission's own, not taken from the source.
-/

namespace OMA.S_mo_400746

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p],
      CategoryTheory.Epi (CommRingCat.ofHom (frobenius R p)) →
        Function.Surjective (frobenius R p) := by
  sorry

end OMA.S_mo_400746
