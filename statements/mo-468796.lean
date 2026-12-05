import Mathlib

/-!
# Hahn representation of well-ordered commutative monoids

Source: https://mathoverflow.net/questions/468796
Credit: @marcusbuffett

A well-ordered commutative monoid with least element zero and
translation-invariant strict order embeds, additively and in order,
into the nonnegative cone of a lexicographically ordered Hahn space
over the reals. This includes non-Archimedean monoids. The Hahn space is
also an ordered rational vector space, so this gives an extension of
the monoid order to such a vector space.
-/

namespace OMA.S_mo_468796

theorem main :
    ∀ (M : Type) [AddCommMonoid M] [LinearOrder M] [IsOrderedCancelAddMonoid M]
      [WellFoundedLT M], (∀ a : M, 0 ≤ a) →
      ∃ (Γ : Type) (_ : LinearOrder Γ) (e : M →+ Lex (HahnSeries Γ ℝ)),
        StrictMono e ∧ ∀ a, 0 ≤ e a := by
  sorry

end OMA.S_mo_468796
