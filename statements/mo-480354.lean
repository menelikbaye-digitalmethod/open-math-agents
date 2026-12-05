import Mathlib

open CategoryTheory CategoryTheory.Limits

universe u v

namespace OMA.S_mo_480354

/-- Open transition maps give open canonical maps in a filtered colimit of
spaces. Closed transition maps can fail to give closed canonical maps, even
for a sequence of compact Hausdorff spaces.
Source: https://mathoverflow.net/questions/480354 -/
theorem main :
    (∀ (J : Type u) [Category.{v} J] [IsFiltered J] (F : J ⥤ TopCat.{u}),
      (∀ ⦃i j : J⦄ (f : i ⟶ j), IsOpenMap (F.map f)) →
      ∀ i : J, IsOpenMap (colimit.ι F i)) ∧
    (∃ F : ℕ ⥤ TopCat.{0},
      (∀ i, CompactSpace (F.obj i)) ∧ (∀ i, T2Space (F.obj i)) ∧
      (∀ ⦃i j : ℕ⦄ (f : i ⟶ j), IsClosedMap (F.map f)) ∧
      ¬ IsClosedMap (colimit.ι F 0)) := by
  sorry

end OMA.S_mo_480354
