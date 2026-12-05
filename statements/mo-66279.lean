import Mathlib

/-!
# Regular monomorphisms of schemes

Source: https://mathoverflow.net/questions/66279
Credit: @bry789123-star

On the way to the question, the post states that for a ring `A` and an ideal `I`,
the quotient map `A → A/I` is the coequalizer, in the category of rings, of the two
projections `A ×_{A/I} A → A` from the fibre product of `A → A/I` with itself.
Since the post works with schemes, rings are taken to be commutative (`CommRingCat`),
and the fibre product is the categorical pullback there. The post's actual question
(whether every locally closed immersion of schemes is an equalizer) is not stated here.
-/

namespace OMA.S_mo_66279

open CategoryTheory CategoryTheory.Limits

universe u

/-- The quotient map `A → A/I` as a morphism of commutative rings. -/
noncomputable abbrev q (A : Type u) [CommRing A] (I : Ideal A) :
    CommRingCat.of A ⟶ CommRingCat.of (A ⧸ I) :=
  CommRingCat.ofHom (Ideal.Quotient.mk I)

theorem main : ∀ (A : Type u) [CommRing A] (I : Ideal A),
    Nonempty (IsColimit (Cofork.ofπ (q A I) (pullback.condition (f := q A I) (g := q A I)))) := by
  sorry

end OMA.S_mo_66279
