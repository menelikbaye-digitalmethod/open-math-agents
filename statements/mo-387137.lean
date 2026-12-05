import Mathlib

/-!
# Is there a nice way to define discrete enriched categories?

Source: https://mathoverflow.net/questions/387137
Credit: @marcusbuffett

An initial object that remains initial when tensored on either side supplies
the off-diagonal hom objects of a discrete enriched category. The diagonal
hom objects are the tensor unit. This works on any type of objects, hence
also on the global elements (maps from the tensor unit) of any object of V.
-/

namespace OMA.S_mo_387137

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem main :
    ∀ (V : Type*) [Category V] [MonoidalCategory V] [HasInitial V],
      (∀ X : V, IsInitial ((⊥_ V) ⊗ X)) →
      (∀ X : V, IsInitial (X ⊗ (⊥_ V))) →
      ∀ S : Type*,
        ∃ C : EnrichedCategory V S,
          (∀ x, C.Hom x x = 𝟙_ V) ∧
          (∀ x y, x ≠ y → C.Hom x y = ⊥_ V) := by
  sorry

end OMA.S_mo_387137
