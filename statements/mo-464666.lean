import Mathlib

/-!
# Localizations that are endofunctors
Source: https://mathoverflow.net/questions/464666

An example for the ordinary-category question: on the poset category of
natural numbers there is a localization endofunctor which is not an equivalence.
-/
namespace OMA.S_mo_464666

open CategoryTheory

theorem main : ∃ F : ℕ ⥤ ℕ,
    F.IsLocalization ((MorphismProperty.isomorphisms ℕ).inverseImage F) ∧
    ¬ F.IsEquivalence := by
  sorry

end OMA.S_mo_464666
